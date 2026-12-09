use super::*;

/// The source of the post-quantum account of the frame transaction library.
const PQ_WALLET: &str = include_str!("../../../test-utils/tests/fixtures/frame_tx/pq_wallet.sol");

#[test]
fn pq_wallet_dispatch_surface() {
    let (db, key) = db_with_std(PQ_WALLET);
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "PqWallet"));

    assert!(surface.diagnostics.is_empty(), "{:?}", surface.diagnostics);
    let signatures = surface
        .methods
        .iter()
        .map(|method| (method.signature.as_str(), method.selector.to_hex()))
        .collect::<Vec<_>>();
    assert_eq!(
        signatures,
        [
            ("validate()", "0x6901f668".to_owned()),
            ("rotate(bytes32)", "0x5858d7c2".to_owned()),
        ]
    );
    let validate = &surface.methods[0];
    assert!(validate.inputs.is_empty());
    assert!(validate.outputs.is_empty());
    let rotate = &surface.methods[1];
    assert_eq!(rotate.inputs.len(), 1);
    assert_eq!(rotate.inputs[0].name, "key");
    assert_eq!(rotate.inputs[0].ty.to_string(), "bytes32");
    assert!(rotate.outputs.is_empty());
    // A call with empty call data is a plain transfer of ether, accepted by the
    // payable fallback; there is no other entry for it.
    let DispatchFallback::Explicit { payable, .. } = &surface.fallback else {
        panic!("expected explicit fallback: {:?}", surface.fallback);
    };
    assert!(*payable);
}

#[test]
fn pq_wallet_abi_json() {
    let (db, key) = db_with_std(PQ_WALLET);
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let abi = contract_abi_json(&db, module, contract_named(&db, module, "PqWallet"))
        .expect("the account has an ABI");
    // `validate` has no inputs and no outputs: its context is supplied by the
    // dispatcher and its Grant leaves the frame by APPROVE. `rotate` has the
    // one ABI input after its context. The payable fallback is the
    // entry for a plain transfer of ether.
    let expected = r#"[
  {
    "inputs": [
      {
        "internalType": "bytes32",
        "name": "key",
        "type": "bytes32"
      }
    ],
    "stateMutability": "nonpayable",
    "type": "constructor"
  },
  {
    "inputs": [],
    "name": "validate",
    "outputs": [],
    "stateMutability": "nonpayable",
    "type": "function"
  },
  {
    "inputs": [
      {
        "internalType": "bytes32",
        "name": "key",
        "type": "bytes32"
      }
    ],
    "name": "rotate",
    "outputs": [],
    "stateMutability": "nonpayable",
    "type": "function"
  },
  {
    "stateMutability": "payable",
    "type": "fallback"
  }
]
"#;
    assert_eq!(abi, expected);
}

fn fixture_name(fixture: &Fixture<&str>) -> &'static str {
    std::path::Path::new(fixture.path())
        .parent()
        .and_then(std::path::Path::file_name)
        .and_then(|name| name.to_str())
        .expect("named fixture directory")
}

fn frame_diagnostics(source: &str) -> Vec<Diagnostic> {
    let (db, key) = db_with_std(source);
    solcore_hir_ty::collect_frontend_diagnostics(&db, module_id_from_key(&db, &key))
}

#[dir_test(dir: "$CARGO_MANIFEST_DIR/tests/fixtures/frame_gallery", glob: "**/main.sol")]
fn frame_context_type_checking(fixture: Fixture<&str>) {
    enum Expected {
        Accepted,
        Exact(&'static str, &'static str),
        Constraint(&'static [&'static str]),
        IncludesConstraint(&'static [&'static str]),
    }
    use Expected::*;

    let name = fixture_name(&fixture);
    let expected = match name {
        "uninitialized_context" | "user_grant_context" => Accepted,
        "verifier_from_input" | "qualified_claim" => Exact(
            "SC0122",
            "constructor `Claim.Claim` is not exported by module `std.frame`",
        ),
        "qualified_verify" | "unqualified_verify" | "verify_pattern" => Exact(
            "SC0122",
            "constructor `Verify.Verify` is not exported by module `std.frame`",
        ),
        "zero_message" => Exact("SC0201", "type mismatch: expected Msg, found numeric"),
        "no_context" => Exact("SC0207", "cannot satisfy trait constraint: (): TxView"),
        "unrequested_scope" => Exact(
            "SC0207",
            "cannot satisfy trait constraint: uint256: GrantContext",
        ),
        "grant_without_context" => IncludesConstraint(&["RunContract", "approveAll", "Grant"]),
        "payable_grant" => Constraint(&["RunContract", "approveAll", "Payable", "Grant"]),
        "self_call_grant" => Constraint(&["RunContract", "approveAll", "SelfCall", "Grant"]),
        "two_contexts" => Constraint(&[
            "RunContract",
            "approveAll",
            "pair<SelfCall, Verify<",
            "Grant",
        ]),
        _ => panic!("missing expectation for {name}"),
    };
    let diagnostics = frame_diagnostics(fixture.content());
    let has_constraint = |diagnostic: &Diagnostic, fragments: &[&str]| {
        diagnostic.code.as_deref() == Some("SC0207")
            && fragments
                .iter()
                .all(|fragment| diagnostic.message.contains(fragment))
    };
    let accepted = match expected {
        Accepted => diagnostics.is_empty(),
        Exact(code, message) => matches!(diagnostics.as_slice(), [diagnostic]
            if diagnostic.code.as_deref() == Some(code) && diagnostic.message == message),
        Constraint(fragments) => matches!(diagnostics.as_slice(), [diagnostic]
            if has_constraint(diagnostic, fragments)),
        IncludesConstraint(fragments) => diagnostics
            .iter()
            .any(|diagnostic| has_constraint(diagnostic, fragments)),
    };
    assert!(accepted, "{name}: {diagnostics:#?}");
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/tests/fixtures/entry_type/declaration",
    glob: "**/main.sol"
)]
fn entry_type_declarations(fixture: Fixture<&str>) {
    let name = fixture_name(&fixture);
    if name == "entry_types_get_no_derived_generic" {
        fn conflicts(source: &str) -> usize {
            diagnostics(source)
                .iter()
                .filter(|diagnostic| {
                    diagnostic.code.as_deref()
                        == Some(DiagnosticCode::TYPECK_GENERIC_DERIVE_CONFLICT)
                        && diagnostic.message.contains("manual Generic impl")
                })
                .count()
        }
        assert_eq!(conflicts(fixture.content()), 0);
        let without_pragma = fixture.content().replace("pragma entry-type Ctx;\n", "");
        assert_eq!(conflicts(&without_pragma), 1);
        return;
    }

    let db = TestDb::default();
    let module = parse_module(&db, fixture.content());
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "Entry"));
    let method = &surface.methods[0];
    if name == "after_an_abi_parameter_is_refused" {
        let [diagnostic] = surface.diagnostics.as_slice() else {
            panic!("{:?}", surface.diagnostics);
        };
        assert_eq!(
            diagnostic.code.as_deref(),
            Some(DiagnosticCode::TYPECK_CONTRACT_ENTRY_PARAMETER)
        );
        assert!(
            diagnostic
                .message
                .contains("must come before the ABI parameters")
        );
        let [label] = diagnostic.labels.as_slice() else {
            panic!("expected one parameter label: {diagnostic:?}");
        };
        assert!(label.is_primary());
        let span = label.span().resolve_to_absolute(&db);
        assert_eq!(
            &fixture.content()[span.start.as_usize()..span.end.as_usize()],
            "c: Ctx"
        );
        assert_eq!(method.signature, "h(uint256)");
        return;
    }

    assert!(surface.diagnostics.is_empty(), "{:?}", surface.diagnostics);
    match name {
        "parameters_are_absent_from_the_dispatch_surface" => {
            assert_eq!(method.signature, "f(uint256)");
            let [input] = method.inputs.as_slice() else {
                panic!("{:?}", method.inputs);
            };
            assert_eq!(input.name, "x");
            assert_eq!(input.ty.to_string(), "uint256");
            assert_eq!(method.selector.to_hex(), "0xb3de648b");
        }
        "only_parameter_gives_an_empty_signature" => {
            assert_eq!(method.signature, "g()");
            assert!(method.inputs.is_empty());
            assert_eq!(method.selector.to_hex(), "0xe2179b8e");
        }
        "results_have_no_abi_outputs" => assert!(method.outputs.is_empty()),
        _ => panic!("missing expectation for {name}"),
    }
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/tests/fixtures/entry_type/user_module",
    glob: "**/main.sol"
)]
fn entry_types_in_user_modules(fixture: Fixture<&str>) {
    let name = fixture_name(&fixture);
    let (signature, inputs, output_count) = match name {
        "user_module_hides_a_parameter" | "naming_a_missing_type_is_ignored" => {
            ("f(uint256)", &["x"][..], 1)
        }
        "user_module_result_has_no_outputs" => ("g()", &[][..], 0),
        "user_module_grant_context" => ("validate()", &[][..], 0),
        _ => panic!("missing expectation for {name}"),
    };
    if name != "naming_a_missing_type_is_ignored" {
        let diagnostics = frame_diagnostics(fixture.content());
        assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
    }

    let (db, key) = db_with_std(fixture.content());
    let module = parse_file_to_hir(&db, db.module_files[&key]).module(&db);
    let surface = contract_dispatch_surface(&db, module, contract_named(&db, module, "C"));
    assert!(
        surface.diagnostics.is_empty(),
        "{name}: {:?}",
        surface.diagnostics
    );
    let [method] = surface.methods.as_slice() else {
        panic!("{name}: {:?}", surface.methods);
    };
    assert_eq!(method.signature, signature);
    assert_eq!(
        method
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        inputs
    );
    assert_eq!(method.outputs.len(), output_count);
}
