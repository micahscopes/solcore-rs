# ETHDebug Format Proposal Sketches (5.1 & 5.2)

This directory contains a minimal JSON Schema 2020-12 overlay on top of
`ethdebug/format` 0.1.0-draft.3 (`952f1bd`) and the PR #424 type schema draft
(`e326f17`), paired with an end-to-end implementation in `solcore-rs` so both
proposals can be validated against real compiled contracts.

## Included Proposals

### 5.1 — Function Halt Context (`program/context/function/halt`)
- Written only with the experimental option `--ethdebug-halt` of the driver (it
  needs `--ethdebug`). The released context schema allows no `halt` key
  (`unevaluatedProperties: false`), so the default output has none and validates
  against the released schemas.
- Adds an optional `halt` property to `schema:ethdebug/format/program/context`.
- Marks an EVM halting instruction (`RETURN`, `STOP`, or `INVALID`) executed
  inside an internal function call, carrying:
  - `identifier` / `declaration` (from `schema:ethdebug/format/program/context/function`)
  - `activation` (optional correlation string matching the `invoke` that opened
    the innermost active frame; like `revert`, the halt unwinds this frame and
    its callers)
  - `kind`: `"return"` | `"stop"` | `"invalid"`
  - `data`: optional `{ pointer }` for `RETURN` output bytes when known

### 5.2 — Typed Data-Location References (`type/complex/reference`)
- Written only with the experimental option `--ethdebug-reference` of the driver
  (it needs `--ethdebug`). Without it, `memory<T>`, `storage<T>` and `calldata<T>`
  are the structs that std defines, as in the default output.
- Adds `"reference"` to `schema:ethdebug/format/type/complex#/$defs/Kind` and
  defines `schema:ethdebug/format/type/complex/reference`.
- Represents first-class typed references such as `memory<T>`, `storage<T>`, and
  `calldata<T>` structurally:
  - `kind`: `"reference"`
  - `location`: optional data location (`"storage"`, `"memory"`, `"calldata"`,
    `"transient"`, `"code"`, `"returndata"`)
  - `contains`: `{ type: <T> }` (the referenced target type)
  - `label`, `class`, `definition`: standard complex type metadata

- The type is written with `"class": "complex"`, so that it validates under the
  released schemas and the type rewrite (ethdebug/format#424) as a kind that a
  consumer does not know, with or without this overlay.

## End-to-End Validation

The default output follows neither proposal: its documents are those of the draft,
and they validate against the released schemas with the #424 types. The output of
`--ethdebug --ethdebug-reference` validates against the released schemas too, since
the type says that it is a complex type. The output of `--ethdebug --ethdebug-halt`
validates against the same schemas overlaid with the schemas in this directory.
`compilation.settings.ethdebugProposals` names the proposals that an output follows,
and is absent from the default output. The options are part of the compilation id
when they are on. Run the conformance and call-stack tests with required schema
validation:

```bash
SOLCORE_REQUIRE_ETHDEBUG_SCHEMAS=1 cargo test -p solcore-driver --test ethdebug
```

The `ethdebug` test binary holds the conformance and call-stack tests. The
schema checks are skipped when the schemas cannot be fetched, unless
`SOLCORE_REQUIRE_ETHDEBUG_SCHEMAS=1` makes that an error, as in CI.

