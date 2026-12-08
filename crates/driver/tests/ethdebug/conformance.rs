//! Conformance of the files `--ethdebug` writes, checked on every program the
//! ethdebug tests use: each directory of `tests/ethdebug` and the inline programs
//! of the CLI tests.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Mutex,
};

use serde_json::Value;

use crate::ethdebug_output;
use crate::ethdebug_schemas;

use ethdebug_output::{
    Output, cases, compile, decode, for_each_in_parallel, immediate_len, opcode_name,
    source_number, source_ranges, type_ids,
};
use ethdebug_schemas::{PinnedSchemas, SchemaSet};

/// What the check of one program counted.
#[derive(Default)]
struct Counts {
    programs: usize,
    instructions: usize,
    with_range: usize,
    with_generated: usize,
    with_neither: usize,
    with_halt: usize,
    ranges: usize,
}

impl Counts {
    fn add(&mut self, other: &Counts) {
        self.programs += other.programs;
        self.instructions += other.instructions;
        self.with_range += other.with_range;
        self.with_generated += other.with_generated;
        self.with_neither += other.with_neither;
        self.with_halt += other.with_halt;
        self.ranges += other.ranges;
    }
}

/// For every program, compiled with `--ethdebug`:
///
/// 1. Every document (resources, compilation, creation program, runtime program
///    of each contract) validates against the pinned ethdebug schemas.
/// 2. The offsets of the instructions begin at 0, increase strictly, and are
///    exactly the instruction starts of an independent decode of the bytecode,
///    which ends where the code ends.
/// 3. Every mnemonic is the name of the opcode at its offset in that decode, and
///    a PUSH has its immediate as the one argument, in hex.
/// 4. An instruction's context holds a source range (pointing to a source file
///    or a compiler-generated `solcore:generated/<reason>` source) or neither,
///    never a `remark`, and nothing else but variables, an `invoke` on a
///    `JUMP` or `JUMPDEST`, a `return` on a `JUMP` and a `revert` on a `REVERT`, each with
///    an activation and an identifier or a declaration.
/// 5. Every source range of every document names a source of the compilation and
///    lies inside its text on character boundaries.
/// 6. Every type identifier resolves in the type table, and every entry of the
///    table can be reached from a program.
/// 7. The bytecode is the same as the one `--bin` writes without debug
///    information.
#[test]
fn every_emitted_document_conforms_to_the_format() {
    let schemas = PinnedSchemas::load(SchemaSet::DraftTypes);
    let total = Mutex::new(Counts::default());
    let cases = cases();
    let expected = 2 * cases.len();
    for_each_in_parallel(cases, |case| {
        let mut counts = Counts::default();
        let output = compile(&case.dir, &["--ethdebug"]);
        check_documents(&case.name, &output, schemas.as_ref());
        let programs = check_programs(&case.name, &output, &mut counts, false);
        check_types(&case.name, &output, &programs);
        check_the_default_follows_no_proposal(&case.name, &output);
        check_bytecode_is_unchanged(&case.name, &case.dir, &output);
        total.lock().unwrap().add(&counts);
    });
    let counts = total.into_inner().unwrap();
    println!(
        "{} programs, {} instructions: {} with a source range, {} with a generated source, {} with neither; {} halts, {} source ranges",
        counts.programs,
        counts.instructions,
        counts.with_range,
        counts.with_generated,
        counts.with_neither,
        counts.with_halt,
        counts.ranges
    );
    // The corpus must exercise every kind of context, or the checks above can
    // pass on documents that hold none of them.
    assert!(
        counts.programs >= expected,
        "{} programs, expected {expected}",
        counts.programs
    );
    assert!(counts.with_range > 0 && counts.with_generated > 0 && counts.with_neither > 0);
    assert!(
        counts.with_halt == 0,
        "the default output has a 5.1 halt context, which the released schema rejects"
    );
}

/// The `halt` context of proposal 5.1 is written only with `--ethdebug-halt`. With
/// it, the documents validate against the released schemas overlaid with the
/// proposal schemas, and the programs that have a `halt` fail the released ones;
/// without it, the same program has none and validates against the released
/// schemas.
#[test]
fn the_halt_context_is_written_only_with_the_experimental_option() {
    let released = PinnedSchemas::load(SchemaSet::DraftTypes);
    let proposals = PinnedSchemas::load(SchemaSet::Proposals);
    let case = cases()
        .into_iter()
        .find(|case| case.name == "tests/ethdebug/calls")
        .unwrap();

    let output = compile(&case.dir, &["--ethdebug", "--ethdebug-halt"]);
    check_documents(&case.name, &output, proposals.as_ref());
    let mut counts = Counts::default();
    check_programs(&case.name, &output, &mut counts, true);
    assert!(
        counts.with_halt > 0,
        "expected at least one 5.1 halt context"
    );
    if let Some(released) = &released {
        let rejected = output.contracts().into_iter().any(|contract| {
            output.programs(&contract).into_iter().any(|(program, _)| {
                let has_halt = program["instructions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|instruction| instruction["context"].get("halt").is_some());
                has_halt
                    && released
                        .validate("schema:ethdebug/format/program", &program)
                        .is_err()
            })
        });
        assert!(rejected, "the released schemas accepted a halt context");
    }
    let halting_id = output.compilation()["id"].clone();
    assert_eq!(
        output.compilation()["settings"]["ethdebugProposals"],
        "5.1-halt (docs/ethdebug-proposals/schemas)"
    );

    let output = compile(&case.dir, &["--ethdebug"]);
    // The option is an input of the compilation, so the id tells the outputs apart.
    assert_ne!(output.compilation()["id"], halting_id);
    check_documents(&case.name, &output, released.as_ref());
    let mut counts = Counts::default();
    check_programs(&case.name, &output, &mut counts, false);
    assert_eq!(counts.with_halt, 0);
    check_the_default_follows_no_proposal(&case.name, &output);
}

/// The default output follows no proposal: the settings are those of the draft,
/// no program has a `halt` context and no type is a `reference`. The documents
/// are then the ones that the draft writes, which validate against the released
/// schemas.
fn check_the_default_follows_no_proposal(name: &str, output: &Output) {
    assert_eq!(
        output.compilation()["settings"],
        serde_json::json!({ "ethdebugTypes": ethdebug::TYPES_DRAFT }),
        "{name}: the settings of the default output"
    );
    if let Some(types) = output.resources()["types"].as_object() {
        assert!(
            types.values().all(|ty| ty["kind"] != "reference"),
            "{name}: the default output has a 5.2 reference type"
        );
    }
    for contract in output.contracts() {
        for (program, _) in output.programs(&contract) {
            assert!(
                program["instructions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|instruction| instruction["context"].get("halt").is_none()),
                "{name}: the default output has a 5.1 halt context"
            );
        }
    }
}

/// The `reference` kind of proposal 5.2 is written only with `--ethdebug-reference`.
/// With it, `memory<T>` is a complex type that says so and names its location and
/// its target, and the documents validate against the released schemas, where it
/// is a kind that a consumer does not know, and against the same schemas overlaid
/// with the proposal schemas. Without it, the same field is the struct that std
/// defines.
#[test]
fn the_reference_type_is_written_only_with_the_experimental_option() {
    let released = PinnedSchemas::load(SchemaSet::DraftTypes);
    let proposals = PinnedSchemas::load(SchemaSet::Proposals);
    let case = cases()
        .into_iter()
        .find(|case| case.name == "tests/ethdebug/types")
        .unwrap();
    let references = |output: &Output| -> Vec<Value> {
        output.resources()["types"]
            .as_object()
            .map(|types| {
                types
                    .values()
                    .filter(|ty| ty["kind"] == "reference")
                    .cloned()
                    .collect()
            })
            .unwrap_or_default()
    };

    let output = compile(&case.dir, &["--ethdebug", "--ethdebug-reference"]);
    check_documents(&case.name, &output, released.as_ref());
    check_documents(&case.name, &output, proposals.as_ref());
    let found = references(&output);
    assert!(!found.is_empty(), "no 5.2 reference type in the output");
    for ty in &found {
        // A kind that the released schemas do not know must say that it is a
        // complex type, or its `contains` is not found and the type is rejected.
        assert_eq!(ty["class"], "complex", "{ty}");
        assert!(
            ty["location"].is_string() && ty["contains"]["type"].is_object(),
            "{ty}"
        );
    }
    let referencing_id = output.compilation()["id"].clone();
    assert_eq!(
        output.compilation()["settings"]["ethdebugProposals"],
        "5.2-reference (docs/ethdebug-proposals/schemas)"
    );

    let output = compile(&case.dir, &["--ethdebug"]);
    assert_ne!(output.compilation()["id"], referencing_id);
    check_documents(&case.name, &output, released.as_ref());
    assert!(references(&output).is_empty());
    check_the_default_follows_no_proposal(&case.name, &output);
}

/// `--ethdebug-reference` changes how a type is described, never whether a
/// variable has one: in every program, as many variable entries carry a `type`
/// with the option as without it. A reference to a target that has no description
/// (`storage<pair<uint256, uint256>>` in `storage-layout`) keeps the struct form.
#[test]
fn the_reference_option_takes_no_type_from_a_variable() {
    fn typed_variables(value: &Value) -> usize {
        match value {
            Value::Object(map) => {
                let here = map
                    .get("variables")
                    .and_then(Value::as_array)
                    .map_or(0, |variables| {
                        variables
                            .iter()
                            .filter(|variable| variable.get("type").is_some())
                            .count()
                    });
                here + map.values().map(typed_variables).sum::<usize>()
            }
            Value::Array(items) => items.iter().map(typed_variables).sum(),
            _ => 0,
        }
    }
    let count = |output: &Output| -> usize {
        output
            .contracts()
            .into_iter()
            .flat_map(|contract| output.programs(&contract))
            .map(|(program, _)| typed_variables(&program))
            .sum()
    };
    let total = Mutex::new((0usize, 0usize));
    for_each_in_parallel(cases(), |case| {
        let plain = count(&compile(&case.dir, &["--ethdebug"]));
        let reference = count(&compile(&case.dir, &["--ethdebug", "--ethdebug-reference"]));
        assert_eq!(
            reference, plain,
            "{}: variable entries with a type, with and without the option",
            case.name
        );
        let mut total = total.lock().unwrap();
        total.0 += 1;
        total.1 += plain;
    });
    let (programs, typed) = total.into_inner().unwrap();
    println!("{programs} programs, {typed} variable entries with a type, the same with the option");
    assert!(typed > 0);
}

/// Both options together name both proposals in the settings, and the
/// compilation id differs from that of the default output and from that of each
/// single option, so that the four outputs of one program are told apart.
#[test]
fn both_experimental_options_together_are_named_and_change_the_id() {
    let proposals = PinnedSchemas::load(SchemaSet::Proposals);
    let case = cases()
        .into_iter()
        .find(|case| case.name == "tests/ethdebug/calls")
        .unwrap();

    let both = compile(
        &case.dir,
        &["--ethdebug", "--ethdebug-halt", "--ethdebug-reference"],
    );
    check_documents(&case.name, &both, proposals.as_ref());
    let mut counts = Counts::default();
    check_programs(&case.name, &both, &mut counts, true);
    assert!(counts.with_halt > 0, "expected a 5.1 halt context");
    assert_eq!(
        both.compilation()["settings"]["ethdebugProposals"],
        "5.1-halt, 5.2-reference (docs/ethdebug-proposals/schemas)"
    );

    let both_id = both.compilation()["id"].clone();
    for flags in [
        &["--ethdebug"][..],
        &["--ethdebug", "--ethdebug-halt"],
        &["--ethdebug", "--ethdebug-reference"],
    ] {
        let single = compile(&case.dir, flags);
        assert_ne!(
            single.compilation()["id"],
            both_id,
            "the id of {flags:?} is the id of both options"
        );
    }
}

/// Property 1.
fn check_documents(name: &str, output: &Output, schemas: Option<&PinnedSchemas>) {
    let Some(schemas) = schemas else { return };
    let mut documents = vec![
        (
            "ethdebug_resources.json".to_owned(),
            "schema:ethdebug/format/info/resources",
        ),
        (
            "ethdebug_compilation.json".to_owned(),
            "schema:ethdebug/format/materials/compilation",
        ),
    ];
    for contract in output.contracts() {
        for suffix in ["_ethdebug.json", "_ethdebug-runtime.json"] {
            documents.push((
                format!("{contract}{suffix}"),
                "schema:ethdebug/format/program",
            ));
        }
    }
    for (file, schema) in documents {
        schemas
            .validate(schema, &output.json(&file))
            .unwrap_or_else(|error| panic!("{name}: {file} does not match {schema}:\n{error}"));
    }
}

/// Properties 2 to 5, for the creation and runtime program of each contract.
/// Returns the programs for the checks that follow.
fn check_programs(name: &str, output: &Output, counts: &mut Counts, halt: bool) -> Vec<Value> {
    let compilation = output.compilation();
    let sources: BTreeMap<u64, &str> = compilation["sources"]
        .as_array()
        .unwrap()
        .iter()
        .map(|source| {
            (
                source_number(&source["id"]),
                source["contents"].as_str().unwrap(),
            )
        })
        .collect();
    let generated_sources: BTreeSet<u64> = compilation["sources"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|source| {
            source["path"]
                .as_str()
                .is_some_and(|path| path.starts_with("solcore:generated/"))
        })
        .map(|source| source_number(&source["id"]))
        .collect();
    let mut all = Vec::new();
    for contract in output.contracts() {
        for (program, code) in output.programs(&contract) {
            let what = format!("{name}: {contract} {}", program["environment"]);
            let instructions = program["instructions"].as_array().unwrap();
            let decoded = decode(&code);

            // 2. Offsets.
            assert_eq!(
                instructions.len(),
                decoded.len(),
                "{what}: instruction count"
            );
            let mut previous: Option<u64> = None;
            for (instruction, expected) in instructions.iter().zip(&decoded) {
                let offset = instruction["offset"].as_u64().unwrap();
                assert!(
                    previous.is_none_or(|previous| previous < offset),
                    "{what}: offset {offset} does not follow {previous:?}"
                );
                previous = Some(offset);
                assert_eq!(offset as usize, expected.pc, "{what}: {instruction}");
                // 3. Mnemonics.
                assert_eq!(
                    instruction["operation"]["mnemonic"],
                    opcode_name(expected.opcode),
                    "{what}: {instruction}"
                );
                assert_eq!(
                    expected.immediate.len(),
                    immediate_len(expected.opcode),
                    "{what}: the immediate of the opcode at {offset} is cut off"
                );
                // The immediate of a PUSH is its one argument, as hex; any other opcode
                // has none.
                let arguments = instruction["operation"].get("arguments");
                if expected.immediate.is_empty() {
                    assert_eq!(arguments, None, "{what}: {instruction}");
                } else {
                    let hex: String = expected
                        .immediate
                        .iter()
                        .map(|byte| format!("{byte:02x}"))
                        .collect();
                    assert_eq!(
                        arguments,
                        Some(&serde_json::json!([format!("0x{hex}")])),
                        "{what}: {instruction}"
                    );
                }

                // 4. Contexts.
                let context = instruction["context"]
                    .as_object()
                    .cloned()
                    .unwrap_or_default();
                // The released format has no `halt` context: it is written only with
                // the experimental option.
                let halt_key = halt.then_some("halt");
                for key in context.keys() {
                    assert!(
                        ["code", "variables", "invoke", "return", "revert"]
                            .into_iter()
                            .chain(halt_key)
                            .any(|allowed| allowed == key.as_str()),
                        "{what}: unexpected `{key}` in {instruction}"
                    );
                }
                if let Some(halt) = context.get("halt") {
                    counts.with_halt += 1;
                    let expected_mnemonic = match halt["kind"].as_str() {
                        Some("return") => "RETURN",
                        Some("stop") => "STOP",
                        Some("invalid") => "INVALID",
                        other => panic!("{what}: unexpected halt kind {other:?}: {instruction}"),
                    };
                    assert_eq!(
                        instruction["operation"]["mnemonic"], expected_mnemonic,
                        "{what}: `halt` on mismatched opcode: {instruction}"
                    );
                    assert!(
                        halt["activation"]
                            .as_str()
                            .is_some_and(|text| !text.is_empty()),
                        "{what}: `halt` without an activation: {instruction}"
                    );
                    assert!(
                        halt["identifier"]
                            .as_str()
                            .is_some_and(|text| !text.is_empty())
                            || halt.get("declaration").is_some(),
                        "{what}: `halt` without a name: {instruction}"
                    );
                }
                for (key, opcode) in [
                    ("invoke", "JUMP or JUMPDEST"),
                    ("return", "JUMP"),
                    ("revert", "REVERT"),
                ] {
                    if let Some(call) = context.get(key) {
                        assert!(
                            opcode
                                .split(" or ")
                                .any(|opcode| instruction["operation"]["mnemonic"] == opcode),
                            "{what}: `{key}` on another opcode: {instruction}"
                        );
                        // A function that the source does not name, a lambda, has a
                        // declaration and no identifier.
                        assert!(
                            call["activation"]
                                .as_str()
                                .is_some_and(|text| !text.is_empty()),
                            "{what}: `{key}` without an activation: {instruction}"
                        );
                        assert!(
                            call["identifier"]
                                .as_str()
                                .is_some_and(|text| !text.is_empty())
                                || call.get("declaration").is_some(),
                            "{what}: `{key}` without a name: {instruction}"
                        );
                    }
                }
                if let Some(invoke) = context.get("invoke") {
                    assert_eq!(invoke["jump"], true, "{what}: {instruction}");
                }
                counts.instructions += 1;
                match context.get("code") {
                    Some(code) => {
                        let source_id = source_number(&code["source"]["id"]);
                        if generated_sources.contains(&source_id) {
                            counts.with_generated += 1;
                        } else {
                            counts.with_range += 1;
                        }
                    }
                    None => counts.with_neither += 1,
                }
            }
            let end = decoded.last().map_or(0, |last| last.end());
            assert_eq!(end, code.len(), "{what}: the instructions end at {end}");

            // 5. Source ranges.
            let mut ranges = Vec::new();
            source_ranges(&program, &mut ranges);
            for range in ranges {
                let contents = sources
                    .get(&range.source)
                    .unwrap_or_else(|| panic!("{what}: source {} is not listed", range.source));
                let end = range.offset + range.length;
                assert!(
                    end as usize <= contents.len(),
                    "{what}: range {}..{end} passes the end of source {} ({} bytes)",
                    range.offset,
                    range.source,
                    contents.len()
                );
                assert!(
                    contents.is_char_boundary(range.offset as usize)
                        && contents.is_char_boundary(end as usize),
                    "{what}: range {}..{end} of source {} splits a character",
                    range.offset,
                    range.source
                );
                counts.ranges += 1;
            }
            counts.programs += 1;
            all.push(program);
        }
    }
    all
}

/// Property 6.
fn check_types(name: &str, output: &Output, programs: &[Value]) {
    let resources = output.resources();
    let table = resources["types"].as_object().unwrap();

    let mut roots = Vec::new();
    for program in programs {
        type_ids(program, &mut roots);
    }
    // The table names other entries of itself (a recursive type, the parts of a
    // mapping). An entry is used when a program reaches it through such names.
    let mut reached = BTreeSet::new();
    let mut pending = roots;
    while let Some(id) = pending.pop() {
        let entry = table
            .get(&id)
            .unwrap_or_else(|| panic!("{name}: `{id}` names no type of the table"));
        if reached.insert(id) {
            type_ids(entry, &mut pending);
        }
    }
    let unused: Vec<&String> = table.keys().filter(|id| !reached.contains(*id)).collect();
    assert!(
        unused.is_empty(),
        "{name}: entries that no program reaches: {unused:?}"
    );
}

/// Property 7: `--ethdebug` writes the same `.bin` and `.bin-runtime` files as
/// `--bin`.
fn check_bytecode_is_unchanged(name: &str, dir: &std::path::Path, with_debug: &Output) {
    let plain = compile(dir, &["--bin"]);
    let bytecode = |output: &Output| -> Vec<String> {
        output
            .files()
            .into_iter()
            .filter(|file| file.ends_with(".bin") || file.ends_with(".bin-runtime"))
            .collect()
    };
    let files = bytecode(&plain);
    assert!(!files.is_empty(), "{name}: --bin wrote no bytecode");
    assert_eq!(files, bytecode(with_debug), "{name}: the files differ");
    for file in files {
        assert_eq!(
            plain.bytes(&file),
            with_debug.bytes(&file),
            "{name}: {file} differs with --ethdebug"
        );
    }
}
