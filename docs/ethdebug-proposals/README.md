# ETHDebug Format Proposal Sketches (5.1 & 5.2)

This directory contains a minimal JSON Schema 2020-12 overlay on top of
`ethdebug/format` 0.1.0-draft.3 (`952f1bd`) and the PR #424 type schema draft
(`e326f17`), paired with an end-to-end implementation in `solcore-rs` so both
proposals can be validated against real compiled contracts.

## Included Proposals

### 5.1 — Function Halt Context (`program/context/function/halt`)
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
- Adds `"reference"` to `schema:ethdebug/format/type/complex#/$defs/Kind` and
  defines `schema:ethdebug/format/type/complex/reference`.
- Represents first-class typed references such as `memory<T>`, `storage<T>`, and
  `calldata<T>` structurally:
  - `kind`: `"reference"`
  - `location`: optional data location (`"storage"`, `"memory"`, `"calldata"`,
    `"transient"`, `"code"`, `"returndata"`)
  - `contains`: `{ type: <T> }` (the referenced target type)
  - `label`, `class`, `definition`: standard complex type metadata

## End-to-End Validation

Run the conformance and call-stack tests with required schema validation:

```bash
SOLCORE_REQUIRE_ETHDEBUG_SCHEMAS=1 cargo test -p solcore-driver --test ethdebug_conformance --test ethdebug_call_stack
```
