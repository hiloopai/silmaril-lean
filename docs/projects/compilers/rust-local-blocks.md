# Selected Rust local blocks

`Frontend.parseSelectedLocalBlock` reads a source slice containing one physical
brace group. `Grammar.parseSelectedLocalBlockPrefixWithFuel` reads that group
from grouped siblings and returns the original remaining siblings. Neither
entry changes `Stmt`, `Block`, `Expr`, the default parsers, the local extern
contract, or the Cell parse/lowering handoff.

The selected block interleaves ordinary statements, decorated free `fn`,
`struct`, `enum` and `use` declarations **within their existing item profiles**,
and unexpanded simple-path macro statements. A trailing ordinary expression is
parsed in the legacy statement context and kept as the tail only at child EOF.
A declaration keeps the item's existing decoration and terminator fields. A
macro keeps its attributes, simple path and bang, physical delimiter spans,
opaque payload trees and optional semicolon span. `()` and `[]` require `;`;
`{}` consumes a following `;` if present. A brace invocation followed by `.` or
`?` is outside this slice, not a statement followed by a retry. `!=` is not a
macro head. A recognized unraw declaration keyword or a simple path plus bare
bang commits; a failed attribute/visibility probe leaves ordinary diagnostics
with the legacy parser. Local macro statements do not admit visibility.

`SelectedLocalBlockPrefix` composes written head and terminator relations,
the bare invocation correspondence, and exact delegate contracts for existing
items and ordinary block steps. It describes the full AST and outer suffix,
not merely success. One fuel unit enters the brace group and one is used per
contents step, including the final empty step. Child EOF is the start of the
closing brace. The ordinary parser receives the remaining fuel; declarations
retain the existing item delegate's EOF-derived budget. At full-slice entry
the budget is `8 * eofByte + 16` and the outer suffix must be empty.

A selected block is not an `Expr` or a function body in an existing File API.
Nested expressions and local function bodies remain legacy; no recursive
selected admission or semantic lowering is implied. `LocalBlock.projectLegacy`
keeps the entire ordinary sequence, combined brace span and tail, or returns
`none` if any declaration or macro statement would be lost. Inner attributes,
local module/trait/impl/union and other declaration heads, macro definitions,
macro expression tails and continuations, and any additional expression syntax
are outside the selected profile. Those exclusions are not claims of Rust
invalidity.

Run `python3 docs/projects/compilers/rust-local-blocks-probe.py` against the #6113
`rustc` 1.85.0 pin, Edition 2024, and compare with the pinned [Rust Reference
statement grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/statements.md).
The root-parse and pre-analysis checks use `RUSTC_BOOTSTRAP=1` only for `-Z`;
stable metadata includes expansion, resolution and type checks. The separate
pre-expansion AST probe distinguishes a brace statement, a semicolon-owning
brace statement and a bare nonbrace macro expression at the end of a block.
An accepted metadata wrapper is not evidence of macro expansion parity, nor
of stable `proc_macro`, `syn` 2.0.98 or `proc-macro2` 1.0.107 API parity.

This is one bounded increment of `RS-AST-01`, not its complete Item/File gate.
