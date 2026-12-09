use std::{collections::BTreeMap, path::PathBuf};

use hir::{
    anchor::DefLocationTable,
    ast::{
        Ident,
        function::{YulExpr, YulExprKind, YulLitKind, YulStmt, YulStmtKind},
    },
    diag::Offset,
    input::SourceFile,
    span::{AnchorId, Span, SpannedElem},
};
use hull::{
    Alt, Arg, CodeBlock, Con, Expr, ExprKind, Function, Object, Pat, PatKind, Program, Stmt,
    StmtKind, Ty,
};
use nameres::{Db as _, ModuleTree, module_id_from_key};
use parser::parse_file_to_hir;
use solcore_sonatina::{
    EvmVersion, TranslationError, render_hull_program, translate_hull_program,
    translate_hull_program_for, translate_hull_program_returning_runtime_entry,
};
use solcore_test_utils::{
    FrontendTestDb, define_frontend_test_db, load_main_source, load_reachable_modules,
    load_reachable_modules_with_file_urls, module_fs_snapshot_for_roots, repo_root_from_manifest,
};
use sonatina_codegen::{EvmCompile, OptLevel};
use sonatina_ir::{Module, ir_writer::ModuleWriter};
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};
use specialize::{SpecializeOptions, specialize_module};

#[salsa::db]
#[derive(Default, Clone)]
struct TestDb {
    storage: salsa::Storage<Self>,
}

#[salsa::db]
impl salsa::Database for TestDb {}

#[salsa::db]
impl hir::Db for TestDb {
    fn def_location_table<'db>(&'db self, file: SourceFile) -> &'db DefLocationTable<'db> {
        parse_file_to_hir(self, file).def_locations(self)
    }
}

#[salsa::db]
impl parser::Db for TestDb {}

define_frontend_test_db!(SourceTestDb, hir_ty);

fn test_span<'db>(db: &'db TestDb) -> Span<'db> {
    let file = SourceFile::new(
        db,
        "memory:///sonatina_lowering.sol"
            .parse()
            .expect("valid URL"),
        Some(String::new()),
    );
    Span::new(AnchorId::root(db, file), Offset::new(0), Offset::new(0))
}

#[test]
fn lowers_word_bool_and_structural_aggregates_to_verified_ir() {
    let db = TestDb::default();
    let span = test_span(&db);
    let word = Ty::word(span);
    let bool_ty = Ty::bool(span);
    let pair = Ty::product(span, word.clone(), bool_ty.clone());
    let sum = Ty::sum(span, Ty::unit(span), pair.clone());
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![
            Function {
                span,
                name: "id".into(),
                args: vec![Arg {
                    span,
                    name: "x".into(),
                    ty: word.clone(),
                }],
                ret: word.clone(),
                body: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Expr::var(span, "x", word.clone())),
                }],
            },
            Function {
                span,
                name: "choose".into(),
                args: vec![Arg {
                    span,
                    name: "flag".into(),
                    ty: bool_ty.clone(),
                }],
                ret: word.clone(),
                body: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Expr {
                        span,
                        ty: word.clone(),
                        kind: ExprKind::If {
                            target: word.clone(),
                            cond: Box::new(Expr::var(span, "flag", bool_ty)),
                            then_expr: Box::new(Expr::word(span, "1")),
                            else_expr: Box::new(Expr::word(span, "0")),
                        },
                    }),
                }],
            },
            Function {
                span,
                name: "aggregate_id".into(),
                args: vec![Arg {
                    span,
                    name: "x".into(),
                    ty: sum.clone(),
                }],
                ret: sum.clone(),
                body: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Expr::var(span, "x", sum)),
                }],
            },
        ],
        objects: Vec::new(),
    };

    let ir = render_hull_program(&db, &program).expect("verified Sonatina lowering");
    assert!(ir.contains("target = \"evm-ethereum-osaka\""), "{ir}");
    assert!(ir.contains("i256"), "{ir}");
    assert!(ir.contains("i1"), "{ir}");
    assert!(ir.contains("type @solcore_product"), "{ir}");
    assert!(ir.contains("enum"), "{ir}");
    assert!(ir.contains(" br ") || ir.contains("\n        br "), "{ir}");
}

#[test]
fn hull_function_symbols_are_injective_and_separate_from_section_entries() {
    let db = TestDb::default();
    let span = test_span(&db);
    let unit = Ty::unit(span);
    let function = |name: &'static str| Function {
        span,
        name: name.into(),
        args: Vec::new(),
        ret: unit.clone(),
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Expr::unit(span)),
        }],
    };
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![function("foo$bar"), function("foo_bar"), function("entry")],
        objects: Vec::new(),
    };

    let ir = render_hull_program(&db, &program).expect("collision-free Sonatina lowering");
    assert!(
        ir.contains("solcore_fn_12_root_2eruntime_7_foo_24bar"),
        "{ir}"
    );
    assert!(
        ir.contains("solcore_fn_12_root_2eruntime_7_foo_5fbar"),
        "{ir}"
    );
    assert!(ir.contains("solcore_fn_12_root_2eruntime_5_entry"), "{ir}");
    assert!(ir.contains("solcore_entry_12_root_2eruntime"), "{ir}");
}

#[test]
fn aggregate_locals_are_zero_initialized_recursively() {
    let db = TestDb::default();
    let span = test_span(&db);
    let word = Ty::word(span);
    let pair = Ty::product(span, word.clone(), word.clone());
    let sum = Ty::sum(span, word.clone(), word.clone());
    let pair_var = || Expr::var(span, "pair", pair.clone());
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![
            Function {
                span,
                name: "main".into(),
                args: Vec::new(),
                ret: word.clone(),
                body: vec![
                    Stmt {
                        span,
                        kind: StmtKind::Let {
                            name: "pair".into(),
                            ty: pair.clone(),
                        },
                    },
                    Stmt {
                        span,
                        kind: StmtKind::Assign {
                            lhs: Expr {
                                span,
                                ty: word.clone(),
                                kind: ExprKind::Fst(Box::new(pair_var())),
                            },
                            rhs: Expr::word(span, "7"),
                        },
                    },
                    Stmt {
                        span,
                        kind: StmtKind::Return(Expr {
                            span,
                            ty: word.clone(),
                            kind: ExprKind::Snd(Box::new(pair_var())),
                        }),
                    },
                ],
            },
            Function {
                span,
                name: "zero_sum".into(),
                args: Vec::new(),
                ret: sum.clone(),
                body: vec![
                    Stmt {
                        span,
                        kind: StmtKind::Let {
                            name: "sum".into(),
                            ty: sum.clone(),
                        },
                    },
                    Stmt {
                        span,
                        kind: StmtKind::Return(Expr::var(span, "sum", sum)),
                    },
                ],
            },
        ],
        objects: Vec::new(),
    };

    let ir = render_hull_program(&db, &program).expect("verified aggregate zero lowering");
    let zero_field_inserts = ir
        .lines()
        .filter(|line| line.contains("insert_value") && line.trim_end().ends_with("0.i256;"))
        .count();
    assert!(zero_field_inserts >= 2, "{ir}");
    assert!(ir.contains("enum.make") && ir.contains("0.i256"), "{ir}");
}

#[test]
fn all_sibling_and_nested_hull_objects_become_embedded_sections() {
    let db = TestDb::default();
    let span = test_span(&db);
    let object = |name: &'static str, inners| Object {
        span,
        name: name.into(),
        code: CodeBlock {
            span,
            stmts: Vec::new(),
            functions: Vec::new(),
        },
        inners,
    };
    let grandchild = object("Grandchild", Vec::new());
    let sibling = object("Sibling", vec![grandchild]);
    let runtime = object("Runtime", Vec::new());
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: Vec::new(),
        objects: vec![object("Root", vec![runtime, sibling])],
    };

    let ir = render_hull_program(&db, &program).expect("complete nested object lowering");
    assert!(ir.contains("embed .runtime as &Runtime"), "{ir}");
    assert!(ir.contains("as &Sibling"), "{ir}");
    assert!(ir.contains("as &Grandchild"), "{ir}");
    assert!(ir.matches("section ").count() >= 4, "{ir}");
}

#[test]
fn lowers_direct_nary_injections_matches_and_terminal_builtins() {
    let db = TestDb::default();
    let span = test_span(&db);
    let word = Ty::word(span);
    let three_way = Ty::sum(
        span,
        word.clone(),
        Ty::sum(span, word.clone(), word.clone()),
    );
    let in_k = |index, value| Expr {
        span,
        ty: three_way.clone(),
        kind: ExprKind::InK {
            index,
            target: three_way.clone(),
            value: Box::new(Expr::word(span, value)),
        },
    };
    let alt = |index, result| Alt {
        span,
        pat: Pat {
            span,
            kind: PatKind::Con(Con::InK(index)),
        },
        binder: format!("value{index}").into(),
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Expr::word(span, result)),
        }],
    };
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![
            Function {
                span,
                name: "pick".into(),
                args: vec![Arg {
                    span,
                    name: "choice".into(),
                    ty: three_way.clone(),
                }],
                ret: word.clone(),
                body: vec![Stmt {
                    span,
                    kind: StmtKind::Match {
                        target: three_way.clone(),
                        scrutinee: Expr::var(span, "choice", three_way.clone()),
                        alts: vec![alt(0, "10"), alt(1, "20"), alt(2, "30")],
                    },
                }],
            },
            Function {
                span,
                name: "halt".into(),
                args: Vec::new(),
                ret: Ty::unit(span),
                body: vec![
                    Stmt {
                        span,
                        kind: StmtKind::Expr(Expr {
                            span,
                            ty: Ty::unit(span),
                            kind: ExprKind::Call {
                                callee: "stop".into(),
                                args: Vec::new(),
                            },
                        }),
                    },
                    Stmt {
                        span,
                        kind: StmtKind::Return(Expr::unit(span)),
                    },
                ],
            },
            Function {
                span,
                name: "main".into(),
                args: Vec::new(),
                ret: word.clone(),
                body: vec![Stmt {
                    span,
                    kind: StmtKind::Return(Expr {
                        span,
                        ty: word,
                        kind: ExprKind::Call {
                            callee: "pick".into(),
                            args: vec![in_k(2, "42")],
                        },
                    }),
                }],
            },
        ],
        objects: Vec::new(),
    };

    let ir = render_hull_program(&db, &program).expect("verified n-ary Sonatina lowering");
    assert!(ir.matches("enum.make").count() >= 2, "{ir}");
    assert!(ir.contains("enum.is_variant"), "{ir}");
    assert!(ir.contains("evm_stop;"), "{ir}");
}

#[test]
fn missing_or_ambiguous_declared_entry_is_rejected() {
    let db = TestDb::default();
    let span = test_span(&db);
    for entries in [
        vec!["missing".into()],
        vec!["first".into(), "second".into()],
    ] {
        let program = Program {
            span,
            entry_points: entries,
            functions: Vec::new(),
            objects: Vec::new(),
        };
        assert!(translate_hull_program(&db, &program).is_err());
    }
}

#[test]
fn runtime_return_wrapper_uses_an_explicit_checked_entry() {
    let db = TestDb::default();
    let span = test_span(&db);
    let function = |name: &str, value: &str| Function {
        span,
        name: name.into(),
        args: Vec::new(),
        ret: Ty::word(span),
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Expr::word(span, value)),
        }],
    };
    let mut program = Program {
        span,
        entry_points: Vec::new(),
        functions: Vec::new(),
        objects: vec![Object {
            span,
            name: "ContractDeploy".into(),
            code: CodeBlock {
                span,
                stmts: Vec::new(),
                functions: Vec::new(),
            },
            inners: vec![Object {
                span,
                name: "Contract".into(),
                code: CodeBlock {
                    span,
                    stmts: Vec::new(),
                    functions: vec![function("main", "7"), function("selected", "42")],
                },
                inners: Vec::new(),
            }],
        }],
    };
    let ordinary_ir = render_hull_program(&db, &program).expect("ordinary empty runtime");
    let ordinary_entry = ordinary_ir
        .split("func public %solcore_entry_19_object0_2einner0_2einit")
        .nth(1)
        .expect("ordinary runtime entry")
        .split("\n}")
        .next()
        .unwrap();
    assert!(ordinary_entry.contains("evm_stop"), "{ordinary_ir}");
    assert!(!ordinary_entry.contains("call "), "{ordinary_ir}");
    let module = translate_hull_program_returning_runtime_entry(&db, &program, "selected")
        .expect("explicit runtime entry");
    let ir = ModuleWriter::new(&module).dump_string();
    let runtime_entry = ir
        .split("func public %solcore_entry_19_object0_2einner0_2einit")
        .nth(1)
        .expect("runtime entry")
        .split("\n}")
        .next()
        .unwrap();
    assert!(runtime_entry.contains("8_selected"), "{ir}");
    assert!(!runtime_entry.contains("4_main"), "{ir}");
    assert!(runtime_entry.contains("evm_return"), "{ir}");

    assert!(translate_hull_program_returning_runtime_entry(&db, &program, "missing").is_err());
    program.objects[0].inners[0].code.functions[1]
        .args
        .push(Arg {
            span,
            name: "arg".into(),
            ty: Ty::word(span),
        });
    assert!(translate_hull_program_returning_runtime_entry(&db, &program, "selected").is_err());
    program.objects[0].inners.clear();
    assert!(translate_hull_program_returning_runtime_entry(&db, &program, "selected").is_err());
    program.objects.clear();
    assert!(translate_hull_program_returning_runtime_entry(&db, &program, "selected").is_err());
}

#[test]
fn source_main_lowers_through_hull_to_verified_ir() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract SimpleMain {
  function main() returns (word) {
    return 42;
  }
}
"#,
    );

    assert!(ir.contains("target = \"evm-ethereum-osaka\""), "{ir}");
    assert!(ir.contains("object @SimpleMainDeploy"), "{ir}");
    assert!(ir.contains("42.i256"), "{ir}");
    insta::assert_snapshot!("source_main_ir", ir);
}

#[test]
fn source_bool_product_sum_and_branches_lower_to_verified_ir() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract AggregateContract {
  enum Choice {Left(word, word) , Right(word)}

  function runtime_flag() returns (bool) {
    let raw : word;
    assembly { raw := callvalue() }
    match (raw) {
      case 0 { return false; }
default { return true; }}
  }

  function choose(flag : bool, x : word, y : word) returns (Choice) {
    if (flag) {
      return Choice.Left(x, y);
    } else {
      return Choice.Right(y);
    }
  }

  function unwrap(value : Choice) returns (word) {
    match (value) {
      case Choice.Left(x, y) { return x; }
case Choice.Right(x) { return x; }}
  }

  function main() returns (word) {
    return unwrap(choose(runtime_flag(), 1, 42));
  }
}
"#,
    );

    assert!(ir.contains("i1"), "{ir}");
    assert!(ir.contains("type @solcore_product"), "{ir}");
    assert!(ir.contains("enum"), "{ir}");
    assert!(ir.contains("enum.make"), "{ir}");
    assert!(ir.contains("enum.extract"), "{ir}");
    assert!(ir.contains(" br ") || ir.contains("\n        br "), "{ir}");
    insta::assert_snapshot!("source_aggregate_ir", ir);
}

#[test]
fn memoryguard_reserves_aligned_literal_space_through_the_unified_allocator() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract MemoryGuardContract {
  function main() returns (word) {
    let guarded : word;
    assembly {
      mstore(0x40, memoryguard(128))
      mstore(0x40, memoryguard(129))
      guarded := mload(0x40)
    }
    return guarded;
  }
}
"#,
    );

    fn has_reservation(ir: &str, requested: usize, expected_aligned: usize) -> bool {
        if (requested + 31) & !31 != expected_aligned {
            return false;
        }
        let Some(round_up) = ir
            .lines()
            .find(|line| line.contains(&format!(" = add {requested}.i256 31.i256;")))
        else {
            return false;
        };
        let rounded_size = round_up
            .trim()
            .split_once('.')
            .map_or(round_up.trim(), |(value, _)| value);
        let Some(alignment) = ir
            .lines()
            .find(|line| line.contains(&format!(" = and {rounded_size} -32.i256;")))
        else {
            return false;
        };
        let aligned_size = alignment
            .trim()
            .split_once('.')
            .map_or(alignment.trim(), |(value, _)| value);
        let Some(malloc) = ir
            .lines()
            .find(|line| line.contains(&format!(" = evm_malloc {aligned_size};")))
        else {
            return false;
        };
        let malloc_result = malloc
            .trim()
            .split_once('.')
            .map_or(malloc.trim(), |(value, _)| value);
        let Some(ptr_to_int) = ir
            .lines()
            .find(|line| line.contains(&format!(" = ptr_to_int {malloc_result} i256;")))
        else {
            return false;
        };
        let ptr_to_int_result = ptr_to_int
            .trim()
            .split_once('.')
            .map_or(ptr_to_int.trim(), |(value, _)| value);
        ir.lines()
            .any(|line| line.contains(&format!(" = add {ptr_to_int_result} {aligned_size};")))
    }

    assert!(has_reservation(&ir, 128, 128), "{ir}");
    assert!(has_reservation(&ir, 129, 160), "{ir}");
    assert!(ir.matches("evm_mstore 64.i256").count() >= 2, "{ir}");
    assert!(ir.contains("evm_mload 64.i256"), "{ir}");
}

#[test]
fn contract_storage_load_and_store_lower_to_snapshotted_verified_ir() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract StorageContract {
  value: word;

  function update(next: word) returns (word) {
    value = next;
    return value;
  }

  function main() returns (word) {
    return update(42);
  }
}
"#,
    );

    assert!(ir.contains("evm_sstore "), "{ir}");
    assert!(ir.contains("evm_sload "), "{ir}");
    insta::assert_snapshot!("source_storage_ir", ir);
}

const FRAME_VALIDATOR: &str = r#"
pragma solcore;
import * from std;
import { txSigHash, secp256k1Verifier, hasClaim, approveFrame } from std.eip8141;

contract FrameValidator {
  key: bytes32;

  function validate() returns (word) {
    if (hasClaim(secp256k1Verifier(), key, txSigHash())) {
      approveFrame(3);
    }
    assembly { revert(0, 0) }
    return 0;
  }

  function main() returns (word) {
    return validate();
  }
}
"#;

#[test]
fn frame_transaction_validator_lowers_to_bogota_instructions() {
    let (_, ir) = lower_source_for(FRAME_VALIDATOR, EvmVersion::Bogota);

    assert!(ir.contains("target = \"evm-ethereum-bogota\""), "{ir}");
    assert!(ir.contains("evm_tx_param "), "{ir}");
    assert!(ir.contains("evm_has_claim "), "{ir}");
    assert!(ir.contains("evm_approve "), "{ir}");
    // `evm_approve` ends its block: the next line is blank or closes the function.
    let after = ir
        .split_once("evm_approve ")
        .expect("evm_approve")
        .1
        .split_once(";\n")
        .expect("end of evm_approve")
        .1;
    assert!(
        after.trim_start_matches(' ').starts_with('\n') || after.starts_with('}'),
        "evm_approve is not a block terminator:\n{ir}"
    );
    insta::assert_snapshot!("frame_validator_bogota_ir", ir);
}

#[test]
fn frame_transaction_validator_compiles_for_bogota_only() {
    fn runtime_bytes(module: Module) -> Result<Vec<u8>, String> {
        let artifacts = EvmCompile::new(module)
            .with_opt_level(OptLevel::O0)
            .compile()
            .map_err(|errors| format!("{errors:?}"))?;
        Ok(artifacts
            .into_iter()
            .flat_map(|artifact| artifact.sections)
            .filter(|(name, _)| name.0.as_str() == "runtime")
            .flat_map(|(_, section)| section.bytes)
            .collect())
    }

    let (bogota, bogota_ir) = lower_source_for(FRAME_VALIDATOR, EvmVersion::Bogota);
    let bytes = runtime_bytes(bogota).expect("bogota compiles the frame opcodes");
    for (opcode, name) in [(0xb0, "TXPARAM"), (0xb4, "HASCLAIM"), (0xaa, "APPROVE")] {
        assert!(
            bytes.contains(&opcode),
            "{name} (0x{opcode:02x}) missing from {bytes:02x?}"
        );
    }

    // The same module text for the osaka target is rejected by Sonatina.
    let (osaka, osaka_ir) = lower_source_for(FRAME_VALIDATOR, EvmVersion::Osaka);
    assert_eq!(
        osaka_ir,
        bogota_ir.replace("evm-ethereum-bogota", "evm-ethereum-osaka")
    );
    let error = runtime_bytes(osaka).expect_err("osaka cannot compile the frame opcodes");
    assert!(error.contains("bogota"), "{error}");
}

const FRAME_ACCOUNT: &str = include_str!("fixtures/frame_tx/frame_account.sol");

/// The runtime bytecode of the frame account sample, which an EVM that runs
/// frame transactions executes end to end (the opcodes are not run here).
#[test]
fn frame_account_sample_compiles_to_bogota_runtime() {
    fn runtime(module: Module, opt_level: OptLevel) -> Vec<u8> {
        let artifacts = EvmCompile::new(module)
            .with_opt_level(opt_level)
            .compile()
            .expect("the frame account compiles for bogota");
        artifacts
            .into_iter()
            .flat_map(|artifact| artifact.sections)
            .filter(|(name, _)| name.0.as_str() == "runtime")
            .flat_map(|(_, section)| section.bytes)
            .collect()
    }
    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    for opt_level in [OptLevel::O0, OptLevel::O2] {
        // The std dispatch derives the method selectors at compile time; with
        // in-memory imports the specializer reports comptime failures.
        let (module, _) = lower_source_target(FRAME_ACCOUNT, true, EvmVersion::Bogota);
        let bytes = runtime(module, opt_level);
        // TXPARAM, FRAMEDATALOAD, FRAMEPARAM, HASCLAIM and APPROVE.
        for (opcode, name) in [
            (0xb0, "TXPARAM"),
            (0xb1, "FRAMEDATALOAD"),
            (0xb3, "FRAMEPARAM"),
            (0xb4, "HASCLAIM"),
            (0xaa, "APPROVE"),
        ] {
            assert!(
                bytes.contains(&opcode),
                "{opt_level:?}: {name} (0x{opcode:02x}) missing from {}",
                hex(&bytes)
            );
        }
        if opt_level == OptLevel::O2 {
            insta::assert_snapshot!("frame_account_bogota_runtime_o2", hex(&bytes));
        }
    }
}

#[test]
fn user_function_named_approve_coexists_with_the_approve_builtin() {
    let (_, ir) = lower_source_for(
        r#"
pragma solcore;
import * from std;

contract Token {
  function approve(spender: word, amount: word) returns (word) {
    return spender + amount;
  }

  function main() returns (word) {
    let seed: word;
    assembly { seed := callvalue() }
    let granted: word = approve(seed, 2);
    if (granted == 4) {
      assembly { approve(0, 0, 3) }
    }
    return granted;
  }
}
"#,
        EvmVersion::Bogota,
    );

    assert!(ir.contains("evm_approve 0.i256 0.i256 3.i256"), "{ir}");
    assert!(ir.contains("approve_5f"), "{ir}");
}

const TRANSACTION_TRACE: &str = r#"
pragma solcore;
contract C {
  function main() returns (word) {
    let a: word;
    assembly {
      a := txtrace(7, 9)
      eventdatacopy(1, 2, 3, 4)
    }
    return a;
  }
}
"#;

fn runtime_bytes(module: Module) -> Result<Vec<u8>, String> {
    let artifacts = EvmCompile::new(module)
        .with_opt_level(OptLevel::O0)
        .compile()
        .map_err(|errors| format!("{errors:?}"))?;
    Ok(artifacts
        .into_iter()
        .flat_map(|artifact| artifact.sections)
        .filter(|(name, _)| name.0.as_str() == "runtime")
        .flat_map(|(_, section)| section.bytes)
        .collect())
}

#[test]
fn transaction_trace_builtins_lower_with_the_first_argument_as_the_first_operand() {
    let (module, ir) = lower_source_for(TRANSACTION_TRACE, EvmVersion::Bogota);

    // `param` and `index` are the first operands, the top of the stack.
    assert!(ir.contains("evm_tx_trace 7.i256 9.i256"), "{ir}");
    assert!(
        ir.contains("evm_event_data_copy 1.i256 2.i256 3.i256 4.i256"),
        "{ir}"
    );

    // The pushes run from the last operand to the first, so the first operand is
    // on top when the opcode runs.
    let bytes = runtime_bytes(module).expect("bogota compiles the transaction trace opcodes");
    for (sequence, name) in [
        (&[0x60, 9, 0x60, 7, 0xb6][..], "TXTRACE"),
        (
            &[0x60, 4, 0x60, 3, 0x60, 2, 0x60, 1, 0xb7][..],
            "EVENTDATACOPY",
        ),
    ] {
        assert!(
            bytes
                .windows(sequence.len())
                .any(|window| window == sequence),
            "{name} sequence {sequence:02x?} missing from {bytes:02x?}"
        );
    }
}

#[test]
fn transaction_trace_builtins_compile_for_bogota_only() {
    let (osaka, _) = lower_source_for(TRANSACTION_TRACE, EvmVersion::Osaka);
    let error =
        runtime_bytes(osaka).expect_err("osaka cannot compile the transaction trace opcodes");
    assert!(error.contains("bogota"), "{error}");
}

#[test]
fn transaction_trace_wrappers_lower_to_bogota_instructions() {
    let (module, ir) = lower_source_for(
        r#"
pragma solcore;
import * from std;
import { txtrace, eventdatacopy } from std.opcodes;
import { frameModeAssert, txTraceEventDataLength } from std.eip7906;

contract Trace {
  function main() returns (word) {
    let size: word = txtrace(txTraceEventDataLength(), 0);
    eventdatacopy(0, 128, 0, size);
    return frameModeAssert();
  }
}
"#,
        EvmVersion::Bogota,
    );

    assert!(ir.contains("evm_tx_trace "), "{ir}");
    assert!(ir.contains("evm_event_data_copy "), "{ir}");
    let bytes = runtime_bytes(module).expect("bogota compiles the transaction trace opcodes");
    for (opcode, name) in [(0xb6, "TXTRACE"), (0xb7, "EVENTDATACOPY")] {
        assert!(
            bytes.contains(&opcode),
            "{name} (0x{opcode:02x}) missing from {bytes:02x?}"
        );
    }
}

#[test]
fn source_bit_not_lowers_to_verified_evm_not() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
import * from std;

contract BitNotContract {
  function main() public returns (word) {
    let value:word;
    assembly { value := callvalue() }
    return ~value;
  }
}
"#,
    );

    assert!(ir.contains(" = not "), "{ir}");
}

#[test]
fn inline_yul_for_init_binding_remains_in_loop_scope() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract LoopContract {
  function main() returns (word) {
    let result : word;
    assembly {
      result := 0
      for { let i := 0 } lt(i, 3) { i := add(i, 1) } {
        result := add(result, i)
      }
    }
    return result;
  }
}
"#,
    );

    assert!(ir.contains("phi"), "{ir}");
    assert!(ir.contains("jump"), "{ir}");
}

#[test]
fn inline_yul_functions_lower_arguments_multi_returns_leave_and_recursion() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract InlineYulFunctions {
  function main() returns (word) {
    let left : word;
    let right : word;
    let result : word;
    assembly {
      function clamp(x) -> y {
        y := x
        if gt(x, 3) {
          y := 3
          leave
        }
        y := add(y, 100)
      }
      function pair(x) -> a, b {
        a := x
        b := add(x, 1)
      }
      function recursiveSum(n) -> total {
        switch n
        case 0 { total := 0 }
        default { total := add(n, recursiveSum(sub(n, 1))) }
      }
      left, right := pair(clamp(9))
      result := add(add(left, right), recursiveSum(3))
    }
    return result;
  }
}
"#,
    );

    let yul_functions = ir
        .lines()
        .filter(|line| line.starts_with("func private %solcore_yul_fn_"))
        .count();
    assert_eq!(yul_functions, 3, "{ir}");
    assert!(ir.contains("-> (i256, i256)"), "{ir}");
    assert!(
        ir.lines().any(|line| {
            line.contains("call %solcore_yul_fn_") && line.contains("12_recursiveSum")
        }),
        "{ir}"
    );
}

#[test]
fn inline_yul_named_returns_preserve_zero_defaults_and_position() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract InlineYulNamedReturns {
  function main() returns (word) {
    let x : word;
    let y : word;
    let z : word;
    let result : word;
    assembly {
      function partialTriple(useLeave) -> first, second, third {
        if useLeave {
          first := 11
          leave
        }
        second := 22
        third := 33
      }

      let a, b, c := partialTriple(1)
      x, y, z := partialTriple(0)

      // Allocate six words using the shared free pointer at 0x40.
      let buf := mload(0x40)
      mstore(0x40, add(buf, 192))
      mstore(buf, a)
      mstore(add(buf, 32), b)
      mstore(add(buf, 64), c)
      mstore(add(buf, 96), x)
      mstore(add(buf, 128), y)
      mstore(add(buf, 160), z)
      result := add(a, add(b, add(c, add(x, add(y, z)))))
    }
    return result;
  }
}
"#,
    );

    assert_eq!(
        ir.lines()
            .filter(|line| line.trim() == "return (11.i256, 0.i256, 0.i256);")
            .count(),
        1,
        "leave must return (first, second-default, third-default):\n{ir}"
    );
    assert_eq!(
        ir.lines()
            .filter(|line| line.trim() == "return (0.i256, 22.i256, 33.i256);")
            .count(),
        1,
        "fallthrough must return (first-default, second, third):\n{ir}"
    );

    fn call_results(line: &str) -> Vec<&str> {
        let (results, _) = line
            .trim()
            .split_once(" = call ")
            .expect("multi-return call");
        results
            .strip_prefix('(')
            .and_then(|results| results.strip_suffix(')'))
            .expect("parenthesized call results")
            .split(", ")
            .map(|result| result.split_once('.').expect("typed call result").0)
            .collect()
    }

    let calls = ir
        .lines()
        .filter(|line| {
            line.contains(" = call %solcore_yul_fn_") && line.contains("13_partialTriple")
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 2, "{ir}");
    assert!(calls[0].trim_end().ends_with(" 1.i256;"), "{ir}");
    assert!(calls[1].trim_end().ends_with(" 0.i256;"), "{ir}");
    let let_results = call_results(calls[0]);
    let assignment_results = call_results(calls[1]);
    assert_eq!(let_results.len(), 3, "{ir}");
    assert_eq!(assignment_results.len(), 3, "{ir}");

    let (_, stores) = ir.split_once(calls[1]).expect("second call");
    let buffer = stores
        .lines()
        .find_map(|line| line.trim().strip_suffix(".i256 = evm_mload 64.i256;"))
        .expect("load buffer base from the free pointer");
    for (index, value) in let_results
        .into_iter()
        .chain(assignment_results)
        .enumerate()
    {
        let offset = 32 * index;
        let address = if offset == 0 {
            buffer
        } else {
            let add = format!(".i256 = add {buffer} {offset}.i256;");
            stores
                .lines()
                .find_map(|line| line.trim().strip_suffix(&add))
                .unwrap_or_else(|| panic!("missing buffer address at offset {offset}:\n{ir}"))
        };
        assert!(
            stores
                .lines()
                .any(|line| line.trim() == format!("evm_mstore {address} {value};")),
            "multi-return position at buffer offset {offset}:\n{ir}"
        );
    }
}

#[test]
fn inline_yul_rejects_stores_in_the_backend_slot_and_past_the_fixed_region() {
    let error = try_lower_source_target(
        r#"
pragma solcore;
contract C {
  function main() returns (word) {
    assembly {
      mstore(0x80, 1)
      mstore(0xa0, 2)
    }
    return 0;
  }
}
"#,
        false,
        EvmVersion::Osaka,
    )
    .err()
    .expect("Sonatina must reject both absolute stores");
    let message = error.message();
    assert_eq!(message.matches("IR0612").count(), 2, "{message}");
    assert!(message.contains("touches backend-owned slot"), "{message}");
    assert!(message.contains("access range [0x80, 0xa0)"), "{message}");
    assert!(
        message.contains("access range [0xa0, 0xc0) exceeds limit 0xa0"),
        "{message}"
    );
}

#[test]
fn inline_yul_functions_support_forward_calls_and_mutual_recursion() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract InlineYulMutualRecursion {
  function main() returns (word) {
    let result : word;
    assembly {
      result := even(6)
      function even(n) -> value {
        switch n
        case 0 { value := 1 }
        default { value := odd(sub(n, 1)) }
      }
      function odd(n) -> value {
        switch n
        case 0 { value := 0 }
        default { value := even(sub(n, 1)) }
      }
    }
    return result;
  }
}
"#,
    );

    let function_name = |marker: &str| {
        ir.lines()
            .find_map(|line| {
                line.strip_prefix("func private %")
                    .and_then(|line| line.split_once('('))
                    .map(|(name, _)| name)
                    .filter(|name| name.contains(marker))
                    .map(str::to_owned)
            })
            .unwrap_or_else(|| panic!("missing `{marker}` definition:\n{ir}"))
    };
    let even = function_name("4_even");
    let odd = function_name("3_odd");
    assert!(ir.matches(&format!("call %{even}")).count() >= 2, "{ir}");
    assert!(ir.contains(&format!("call %{odd}")), "{ir}");
}

#[test]
fn inline_yul_call_arguments_evaluate_right_to_left_without_reordering_parameters() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract InlineYulArgumentOrder {
  function main() returns (word) {
    let result : word;
    assembly {
      function left() -> value {
        sstore(0, 1)
        value := 11
      }
      function right() -> value {
        sstore(1, 2)
        value := 7
      }
      function subtract(leftValue, rightValue) -> value {
        value := sub(leftValue, rightValue)
      }
      result := subtract(left(), right())
    }
    return result;
  }
}
"#,
    );

    fn find_call<'a>(lines: &[&'a str], name: &str) -> Option<(usize, &'a str)> {
        lines
            .iter()
            .enumerate()
            .find(|(_, line)| line.contains(" = call %solcore_yul_fn_") && line.contains(name))
            .map(|(index, line)| (index, line.trim()))
    }

    fn call_result(line: &str) -> Option<&str> {
        line.split_once(" = call ")
            .and_then(|(result, _)| result.split_once('.').map(|(value, _)| value))
    }

    let lines = ir.lines().collect::<Vec<_>>();
    let (right_index, right_call) =
        find_call(&lines, "5_right").unwrap_or_else(|| panic!("missing right call:\n{ir}"));
    let (left_index, left_call) =
        find_call(&lines, "4_left").unwrap_or_else(|| panic!("missing left call:\n{ir}"));
    let (subtract_index, subtract_call) =
        find_call(&lines, "8_subtract").unwrap_or_else(|| panic!("missing subtract call:\n{ir}"));
    assert!(right_index < left_index, "{ir}");
    assert!(left_index < subtract_index, "{ir}");

    let left = call_result(left_call).unwrap_or_else(|| panic!("call has no result: {left_call}"));
    let right =
        call_result(right_call).unwrap_or_else(|| panic!("call has no result: {right_call}"));
    assert!(
        subtract_call.ends_with(&format!(" {left} {right};")),
        "{ir}"
    );
}

#[test]
fn inline_yul_function_names_are_isolated_between_assembly_blocks() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
contract InlineYulFunctionScopes {
  function main() returns (word) {
    let result : word;
    assembly {
      function value() -> result { result := 1 }
      result := value()
    }
    assembly {
      function value() -> result { result := 2 }
      result := add(result, value())
    }
    return result;
  }
}
"#,
    );

    let definitions = ir
        .lines()
        .filter(|line| {
            line.starts_with("func private %solcore_yul_fn_") && line.contains("5_value")
        })
        .count();
    assert_eq!(definitions, 2, "{ir}");
    assert!(ir.contains("return 1.i256"), "{ir}");
    assert!(ir.contains("return 2.i256"), "{ir}");
}

#[test]
fn zero_return_inline_yul_function_calls_are_valid_expression_statements() {
    let db = TestDb::default();
    let span = test_span(&db);
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![Function {
            span,
            name: "main".into(),
            args: Vec::new(),
            ret: Ty::unit(span),
            body: vec![
                Stmt {
                    span,
                    kind: StmtKind::Assembly(vec![
                        yul_function(
                            &db,
                            span,
                            "touch",
                            &[],
                            &[],
                            vec![YulStmt {
                                span,
                                kind: YulStmtKind::Expr(yul_call(
                                    &db,
                                    span,
                                    "sstore",
                                    vec![yul_number(span, "0"), yul_number(span, "1")],
                                )),
                            }],
                        ),
                        YulStmt {
                            span,
                            kind: YulStmtKind::Expr(yul_call(&db, span, "touch", Vec::new())),
                        },
                    ]),
                },
                Stmt {
                    span,
                    kind: StmtKind::Return(Expr::unit(span)),
                },
            ],
        }],
        objects: Vec::new(),
    };

    let ir = render_hull_program(&db, &program).expect("zero-return Yul call statement");
    assert!(
        ir.lines()
            .any(|line| { line.contains("call %solcore_yul_fn_") && line.contains("5_touch") }),
        "{ir}"
    );
    assert!(ir.contains("evm_sstore 0.i256 1.i256"), "{ir}");
}

#[test]
fn inline_yul_functions_do_not_capture_outer_values() {
    let db = TestDb::default();
    let span = test_span(&db);
    let word = Ty::word(span);
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![Function {
            span,
            name: "main".into(),
            args: Vec::new(),
            ret: word.clone(),
            body: vec![
                Stmt {
                    span,
                    kind: StmtKind::Let {
                        name: "outer".into(),
                        ty: word.clone(),
                    },
                },
                Stmt {
                    span,
                    kind: StmtKind::Assembly(vec![yul_function(
                        &db,
                        span,
                        "capture",
                        &[],
                        &["result"],
                        vec![yul_assign(
                            &db,
                            span,
                            &["result"],
                            yul_ident_expr(&db, span, "outer"),
                        )],
                    )]),
                },
                Stmt {
                    span,
                    kind: StmtKind::Return(Expr::var(span, "outer", word)),
                },
            ],
        }],
        objects: Vec::new(),
    };

    let error = render_hull_program(&db, &program).expect_err("capture must be rejected");
    assert!(
        error
            .to_string()
            .contains("undefined Hull variable `outer`"),
        "{error}"
    );
}

#[test]
fn inline_yul_functions_do_not_inherit_outer_loop_targets() {
    let db = TestDb::default();
    let span = test_span(&db);
    let program = Program {
        span,
        entry_points: Vec::new(),
        functions: vec![Function {
            span,
            name: "main".into(),
            args: Vec::new(),
            ret: Ty::unit(span),
            body: vec![Stmt {
                span,
                kind: StmtKind::Assembly(vec![YulStmt {
                    span,
                    kind: YulStmtKind::For {
                        init: Vec::new(),
                        cond: yul_number(span, "1"),
                        post: Vec::new(),
                        body: vec![yul_function(
                            &db,
                            span,
                            "badBreak",
                            &[],
                            &[],
                            vec![YulStmt {
                                span,
                                kind: YulStmtKind::Break,
                            }],
                        )],
                    },
                }]),
            }],
        }],
        objects: Vec::new(),
    };

    let error = render_hull_program(&db, &program).expect_err("break target must not be captured");
    assert!(
        error.to_string().contains("inline Yul break outside loop"),
        "{error}"
    );
}

#[test]
fn polymorphic_yul_terminators_end_value_returning_functions() {
    let (_, ir) = lower_source(
        r#"
pragma solcore;
function viaStop<a>() returns (a) {
  assembly { stop() }
}

function viaInvalid<a>() returns (a) {
  assembly { invalid() }
}

function viaSelfdestruct<a>(beneficiary : word) returns (a) {
  assembly { selfdestruct(beneficiary) }
}

function viaRevert<a>() returns (a) {
  assembly { revert(0, 0) }
}

function useWord(value : word) returns () {}

contract Terminators {
  function main() public returns () {
    useWord(viaStop());
    useWord(viaInvalid());
    useWord(viaSelfdestruct(0));
    useWord(viaRevert());
  }
}
"#,
    );

    for terminator in ["evm_stop", "evm_invalid", "evm_self_destruct", "evm_revert"] {
        assert!(
            ir.contains(terminator),
            "missing `{terminator}` in IR:\n{ir}"
        );
    }
}

#[test]
fn literal_revert_preserves_its_payload() {
    let (_, ir) = lower_source_with_file_url_imports(
        r#"
pragma solcore;
import * from std;

function main() returns () {
  revertLit("regression");
}
"#,
    );

    assert!(
        ir.contains(
            "evm_mstore 0.i256 51742830256026659749340190198256018476660749296622628429459974050780444360704.i256"
        ),
        "{ir}"
    );
    assert!(ir.contains("evm_revert 0.i256 10.i256"), "{ir}");
}

#[test]
fn literal_revert_enforces_one_word_message_boundary() {
    let db = TestDb::default();
    let span = test_span(&db);
    let program = |message: &str| Program {
        span,
        entry_points: Vec::new(),
        functions: vec![Function {
            span,
            name: "main".into(),
            args: Vec::new(),
            ret: Ty::unit(span),
            body: vec![Stmt {
                span,
                kind: StmtKind::Revert(message.to_owned()),
            }],
        }],
        objects: Vec::new(),
    };

    let empty = render_hull_program(&db, &program("")).expect("empty revert payload");
    assert!(empty.contains("evm_mstore 0.i256 0.i256"), "{empty}");
    assert!(empty.contains("evm_revert 0.i256 0.i256"), "{empty}");

    let full = render_hull_program(&db, &program("12345678901234567890123456789012"))
        .expect("32-byte revert payload");
    assert!(full.contains("evm_revert 0.i256 32.i256"), "{full}");

    let error = render_hull_program(&db, &program("123456789012345678901234567890123"))
        .expect_err("33-byte revert payload must be rejected");
    assert!(
        error
            .to_string()
            .contains("literal revert message exceeds one EVM word"),
        "{error}"
    );
}

fn yul_ident<'db>(db: &'db TestDb, span: Span<'db>, name: &str) -> SpannedElem<'db, Ident<'db>> {
    SpannedElem::new(Ident::new(db, name.to_owned()), span)
}

fn yul_number<'db>(span: Span<'db>, value: &str) -> YulExpr<'db> {
    YulExpr {
        span,
        kind: YulExprKind::Lit(YulLitKind::Number(value.to_owned())),
    }
}

fn yul_ident_expr<'db>(db: &'db TestDb, span: Span<'db>, name: &str) -> YulExpr<'db> {
    YulExpr {
        span,
        kind: YulExprKind::Ident(yul_ident(db, span, name)),
    }
}

fn yul_call<'db>(
    db: &'db TestDb,
    span: Span<'db>,
    name: &str,
    args: Vec<YulExpr<'db>>,
) -> YulExpr<'db> {
    YulExpr {
        span,
        kind: YulExprKind::Call {
            name: yul_ident(db, span, name),
            args,
        },
    }
}

fn yul_assign<'db>(
    db: &'db TestDb,
    span: Span<'db>,
    names: &[&str],
    value: YulExpr<'db>,
) -> YulStmt<'db> {
    YulStmt {
        span,
        kind: YulStmtKind::Assign {
            names: names.iter().map(|name| yul_ident(db, span, name)).collect(),
            value,
        },
    }
}

fn yul_function<'db>(
    db: &'db TestDb,
    span: Span<'db>,
    name: &str,
    params: &[&str],
    rets: &[&str],
    body: Vec<YulStmt<'db>>,
) -> YulStmt<'db> {
    YulStmt {
        span,
        kind: YulStmtKind::FunctionDef {
            name: yul_ident(db, span, name),
            params: params
                .iter()
                .map(|param| yul_ident(db, span, param))
                .collect(),
            rets: rets.iter().map(|ret| yul_ident(db, span, ret)).collect(),
            body,
        },
    }
}

fn lower_source(source: &str) -> (Module, String) {
    lower_source_inner(source, false)
}

fn lower_source_for(source: &str, evm_version: EvmVersion) -> (Module, String) {
    lower_source_target(source, false, evm_version)
}

fn lower_source_with_file_url_imports(source: &str) -> (Module, String) {
    lower_source_inner(source, true)
}

fn lower_source_inner(source: &str, file_url_imports: bool) -> (Module, String) {
    lower_source_target(source, file_url_imports, EvmVersion::Osaka)
}

fn lower_source_target(
    source: &str,
    file_url_imports: bool,
    evm_version: EvmVersion,
) -> (Module, String) {
    let module =
        try_lower_source_target(source, file_url_imports, evm_version).expect("Sonatina lowering");
    assert_verified(&module);
    let ir = ModuleWriter::new(&module).dump_string();
    (module, ir)
}

fn try_lower_source_target(
    source: &str,
    file_url_imports: bool,
    evm_version: EvmVersion,
) -> Result<Module, TranslationError> {
    let db = Box::leak(Box::new(SourceTestDb::default()));
    let entry = load_main_source(db, source);
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let main_root = PathBuf::from("/main");
    let std_root = repo.join("std");
    let tree = ModuleTree::new(&*db, main_root, std_root.clone(), BTreeMap::new());
    db.set_module_tree(tree);
    let snapshot = module_fs_snapshot_for_roots(&*db, [std_root.as_path()]);
    db.set_module_fs_snapshot(snapshot);
    if file_url_imports {
        load_reachable_modules_with_file_urls(db, entry.clone());
    } else {
        load_reachable_modules(db, entry.clone());
    }

    let entry_id = module_id_from_key(&*db, &entry);
    let _ = nameres::resolve_reachable_full(&*db, entry_id);
    assert_eq!(
        nameres::reachable_diagnostics(&*db, entry_id),
        &[],
        "name-resolution diagnostics"
    );
    assert_eq!(
        hir_ty::infer::reachable_typeck_diagnostics(&*db, entry_id),
        &[],
        "type-checking diagnostics"
    );

    let file = db.module_file(entry_id).expect("entry source file");
    let hir = parse_file_to_hir(&*db, file).module(&*db);
    let specialized = specialize_module(&*db, hir, SpecializeOptions::default());
    assert_eq!(
        specialized.diagnostics,
        Vec::new(),
        "specialization diagnostics"
    );
    let emitted = hull::emit_module(&*db, &specialized.module, hull::EmitOptions::default());
    assert_eq!(emitted.diagnostics, Vec::new(), "Hull emission diagnostics");
    assert_eq!(
        hull::check_program_with_db(&*db, &emitted.program),
        Vec::new(),
        "Hull check diagnostics"
    );

    translate_hull_program_for(&*db, &emitted.program, evm_version)
}

fn assert_verified(module: &Module) {
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert!(
        !report.has_errors(),
        "Sonatina verification failed:\n{report}"
    );
}

#[path = "source_regressions/mod.rs"]
mod source_regressions;

const DISPATCH_BASIC_SHAPE: &str = r#"
pragma solcore;
import * from std;
import * from std.dispatch;

contract DispatchBasicShape {
  function id(x : uint256) public returns (uint256) {
    return x;
  }

  function answer() public returns (uint256) {
    return uint256(42);
  }
}
"#;

/// The O2 runtime of two ordinary contracts, byte for byte. A change to
/// `std.dispatch` that is meant to leave ordinary contracts alone (the frame
/// transaction entry code adds instances next to the ordinary ones) must keep
/// these bytes: the snapshots are not to be accepted when they change.
#[test]
fn ordinary_dispatch_runtime_is_pinned() {
    fn runtime_hex(source: &str) -> String {
        let (module, _) = lower_source_target(source, true, EvmVersion::Osaka);
        let artifacts = EvmCompile::new(module)
            .with_opt_level(OptLevel::O2)
            .compile()
            .expect("the contract compiles");
        artifacts
            .into_iter()
            .flat_map(|artifact| artifact.sections)
            .filter(|(name, _)| name.0.as_str() == "runtime")
            .flat_map(|(_, section)| section.bytes)
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    insta::assert_snapshot!(
        "ordinary_dispatch_answer_o2",
        runtime_hex(include_str!("../../../tests/e2e/00answer/main.sol"))
    );
    insta::assert_snapshot!(
        "ordinary_dispatch_basic_shape_o2",
        runtime_hex(DISPATCH_BASIC_SHAPE)
    );
}

/// More classes of ordinary contract, pinned the same way: payable methods
/// (`payable`, `weth9`), a user-written fallback (`fallback`), methods with
/// several parameters and a constructor with arguments (`mini-erc20`), string,
/// bytes and fixed-size ABI values (`abi-encode-types`), algebraic data types
/// (`abi-batch-adt`) and arrays (`abi-array-sum`). The pins are the O2 runtime
/// bytes, and for the contracts with a constructor the O2 creation code, as the
/// compiler before the frame transaction entry code made them. The snapshots are
/// not to be accepted when they change.
#[test]
fn ordinary_dispatch_classes_are_pinned() {
    fn section_hex(source: &str, section: &str) -> String {
        let (module, _) = lower_source_target(source, true, EvmVersion::Osaka);
        let artifacts = EvmCompile::new(module)
            .with_opt_level(OptLevel::O2)
            .compile()
            .expect("the contract compiles");
        artifacts
            .into_iter()
            .flat_map(|artifact| artifact.sections)
            .filter(|(name, _)| name.0.as_str() == section)
            .flat_map(|(_, section)| section.bytes)
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    insta::assert_snapshot!(
        "ordinary_payable_o2",
        section_hex(
            include_str!("../../../tests/e2e/payable/main.sol"),
            "runtime"
        )
    );
    insta::assert_snapshot!(
        "ordinary_weth9_o2",
        section_hex(include_str!("../../../tests/e2e/weth9/main.sol"), "runtime")
    );
    insta::assert_snapshot!(
        "ordinary_fallback_o2",
        section_hex(
            include_str!("../../../tests/e2e/fallback/main.sol"),
            "runtime"
        )
    );
    insta::assert_snapshot!(
        "ordinary_mini_erc20_o2",
        section_hex(
            include_str!("../../../tests/e2e/mini-erc20/main.sol"),
            "runtime"
        )
    );
    insta::assert_snapshot!(
        "ordinary_mini_erc20_creation_o2",
        section_hex(
            include_str!("../../../tests/e2e/mini-erc20/main.sol"),
            "init"
        )
    );
    insta::assert_snapshot!(
        "ordinary_payable_constructor_creation_o2",
        section_hex(
            include_str!("../../../tests/e2e/payable-ctor/main.sol"),
            "init"
        )
    );
    insta::assert_snapshot!(
        "ordinary_abi_types_o2",
        section_hex(
            include_str!("../../../tests/e2e/abi-encode-types/main.sol"),
            "runtime"
        )
    );
    insta::assert_snapshot!(
        "ordinary_abi_adt_o2",
        section_hex(
            include_str!("../../../tests/e2e/abi-batch-adt/main.sol"),
            "runtime"
        )
    );
    insta::assert_snapshot!(
        "ordinary_abi_array_o2",
        section_hex(
            include_str!("../../../tests/e2e/abi-array-sum/main.sol"),
            "runtime"
        )
    );
}

const PQ_WALLET: &str = include_str!("fixtures/frame_tx/pq_wallet.sol");

/// The post-quantum account, written with the typed frame library, compiles for
/// bogota. Its runtime reads CALLER for the entry checks and uses the frame
/// instructions. The O2 bytes are pinned: an EVM that runs frame transactions
/// executes exactly this code.
#[test]
fn pq_wallet_compiles_to_bogota_runtime() {
    fn runtime(module: Module, opt_level: OptLevel) -> Vec<u8> {
        let artifacts = EvmCompile::new(module)
            .with_opt_level(opt_level)
            .compile()
            .expect("the account compiles for bogota");
        artifacts
            .into_iter()
            .flat_map(|artifact| artifact.sections)
            .filter(|(name, _)| name.0.as_str() == "runtime")
            .flat_map(|(_, section)| section.bytes)
            .collect()
    }
    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }

    for opt_level in [OptLevel::O0, OptLevel::O2] {
        let (module, _) = lower_source_target(PQ_WALLET, true, EvmVersion::Bogota);
        let bytes = runtime(module, opt_level);
        // CALLER, TXPARAM, FRAMEPARAM, HASCLAIM and APPROVE.
        for (opcode, name) in [
            (0x33, "CALLER"),
            (0xb0, "TXPARAM"),
            (0xb3, "FRAMEPARAM"),
            (0xb4, "HASCLAIM"),
            (0xaa, "APPROVE"),
        ] {
            assert!(
                bytes.contains(&opcode),
                "{opt_level:?}: {name} (0x{opcode:02x}) missing from {}",
                hex(&bytes)
            );
        }
        if opt_level == OptLevel::O2 {
            insta::assert_snapshot!("pq_wallet_bogota_runtime_o2", hex(&bytes));
        }
    }
}

/// The specialization diagnostics of a program, after the frontend accepted it.
fn specialization_diagnostics(source: &str) -> Vec<String> {
    let db = Box::leak(Box::new(SourceTestDb::default()));
    let entry = load_main_source(db, source);
    let repo = repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
    let main_root = PathBuf::from("/main");
    let std_root = repo.join("std");
    let tree = ModuleTree::new(&*db, main_root, std_root.clone(), BTreeMap::new());
    db.set_module_tree(tree);
    let snapshot = module_fs_snapshot_for_roots(&*db, [std_root.as_path()]);
    db.set_module_fs_snapshot(snapshot);
    load_reachable_modules_with_file_urls(db, entry.clone());

    let entry_id = module_id_from_key(&*db, &entry);
    let _ = nameres::resolve_reachable_full(&*db, entry_id);
    assert_eq!(
        nameres::reachable_diagnostics(&*db, entry_id),
        &[],
        "name-resolution diagnostics"
    );
    assert_eq!(
        hir_ty::infer::reachable_typeck_diagnostics(&*db, entry_id),
        &[],
        "type-checking diagnostics"
    );
    let file = db.module_file(entry_id).expect("entry source file");
    let hir = parse_file_to_hir(&*db, file).module(&*db);
    let specialized = specialize_module(&*db, hir, SpecializeOptions::default());
    specialized
        .diagnostics
        .iter()
        .map(|diagnostic| format!("{diagnostic:?}"))
        .collect()
}

/// A shape that is not well formed is refused at compile time, where its
/// context is entered. The compiler reports the failing comptime binding by
/// name, and each rule has its own binding named with the rule's code (gallery
/// rows 3 to 5 and the two further negative cases of the shape rules).
#[test]
fn ill_formed_shapes_are_refused_at_compile_time() {
    const CASES: [(&str, &str, &str); 5] = [
        (
            "pay_first",
            include_str!(
                "../../hir-ty/tests/fixtures/contract_semantics/frame_gallery_pay_first/main.sol"
            ),
            "comptime let 'shape_error_0x5304_payment_is_approved_before_execution'",
        ),
        (
            "two_handlers",
            include_str!(
                "../../hir-ty/tests/fixtures/contract_semantics/frame_gallery_two_handlers/main.sol"
            ),
            "comptime let 'shape_error_0x5302_the_handlers_own_frame_is_named_exactly_once'",
        ),
        (
            "actions_first",
            include_str!(
                "../../hir-ty/tests/fixtures/contract_semantics/frame_gallery_actions_first/main.sol"
            ),
            "comptime let 'shape_error_0x5301_proof_frames_come_first_then_validation_frames_then_actions'",
        ),
        (
            "exec_only",
            include_str!(
                "../../hir-ty/tests/fixtures/contract_semantics/frame_gallery_exec_only/main.sol"
            ),
            "comptime let 'shape_error_0x5305_the_frames_do_not_approve_both_execution_and_payment'",
        ),
        (
            "double_approval",
            include_str!(
                "../../hir-ty/tests/fixtures/contract_semantics/frame_gallery_double_approval/main.sol"
            ),
            "comptime let 'shape_error_0x5303_a_scope_is_approved_twice'",
        ),
    ];
    for (name, source, binding) in CASES {
        let diagnostics = specialization_diagnostics(source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.contains(binding)),
            "{name}: no specialization diagnostic names {binding}: {diagnostics:#?}"
        );
    }
}

/// Writes the init and runtime sections of the post-quantum account, compiled
/// for bogota at O0 and O2, as hex files `sonatina-<o0|o2>-<init|runtime>.hex`
/// into the directory named by `SOLCORE_ARTIFACT_DIR`:
///
/// `SOLCORE_ARTIFACT_DIR=/path cargo test -p solcore-sonatina --test lowering -- --ignored write_pq_wallet_artifacts`
#[test]
#[ignore = "writes files; set SOLCORE_ARTIFACT_DIR"]
fn write_pq_wallet_artifacts() {
    let dir = PathBuf::from(
        std::env::var_os("SOLCORE_ARTIFACT_DIR").expect("SOLCORE_ARTIFACT_DIR is not set"),
    );
    for (label, opt_level) in [("o0", OptLevel::O0), ("o2", OptLevel::O2)] {
        let (module, _) = lower_source_target(PQ_WALLET, true, EvmVersion::Bogota);
        let artifacts = EvmCompile::new(module)
            .with_opt_level(opt_level)
            .compile()
            .expect("the account compiles for bogota");
        for artifact in artifacts {
            for (name, section) in artifact.sections {
                let hex: String = section
                    .bytes
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect();
                std::fs::write(
                    dir.join(format!("sonatina-{label}-{}.hex", name.0.as_str())),
                    format!("0x{hex}\n"),
                )
                .expect("write the artifact");
            }
        }
    }
}

const DEVNET_CONTRACTS: [(&str, &str); 3] = [
    (
        "lean_account",
        include_str!("fixtures/frame_tx/devnet/lean_account.sol"),
    ),
    (
        "lean_migrator",
        include_str!("fixtures/frame_tx/devnet/lean_migrator.sol"),
    ),
    (
        "paymaster",
        include_str!("fixtures/frame_tx/devnet/paymaster.sol"),
    ),
];

#[test]
fn setselfdelegate_lowers_and_requires_bogota() {
    let (_, source) = DEVNET_CONTRACTS[1];
    for fork in [EvmVersion::Osaka, EvmVersion::Amsterdam, EvmVersion::Bogota] {
        let (module, ir) = lower_source_target(source, true, fork);
        assert!(ir.contains("evm_set_self_delegate "), "{ir}");
        let result = runtime_bytes(module);
        if fork == EvmVersion::Bogota {
            let bytes = result.expect("Bogota supports SETSELFDELEGATE");
            assert!(bytes.contains(&0xa7), "{bytes:02x?}");
        } else {
            let error = result.expect_err("SETSELFDELEGATE needs Bogota");
            assert!(
                error.contains("bogota") && error.contains("evm_set_self_delegate"),
                "{error}"
            );
        }
    }
}

/// Writes creation and runtime artifacts for the three devnet fixtures.
#[test]
#[ignore = "writes files; set SOLCORE_ARTIFACT_DIR"]
fn write_devnet_artifacts() {
    let dir = PathBuf::from(std::env::var_os("SOLCORE_ARTIFACT_DIR").expect("output directory"));
    for (label, source) in DEVNET_CONTRACTS {
        let (module, _) = lower_source_target(source, true, EvmVersion::Bogota);
        let artifacts = EvmCompile::new(module)
            .with_opt_level(OptLevel::O2)
            .compile()
            .expect("the devnet fixture compiles for Bogota");
        for artifact in artifacts {
            for (name, section) in artifact.sections {
                let hex: String = section
                    .bytes
                    .iter()
                    .map(|byte| format!("{byte:02x}"))
                    .collect();
                std::fs::write(
                    dir.join(format!("{label}.sonatina-o2.{}.hex", name.0.as_str())),
                    format!("0x{hex}\n"),
                )
                .expect("write the artifact");
            }
        }
    }
}
