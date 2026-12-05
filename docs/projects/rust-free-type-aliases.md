# Selected free Rust type aliases

The generalized File/Item entry accepts decorated `type Name = Ty;` at file
scope and recursively in inline modules. `GeneralizedItem.freeTypeAlias`
retains the keyword and name (the header), the equals span, the RHS `Ty` with
its existing span, and the terminating semicolon. The enclosing decoration
retains the visibility and outer attributes. After unraw `type` the parser
commits; raw `r#type` does not select the alias production. An alias owns only
one item and leaves its exact remaining siblings.

`FreeTypeAliasTail` specifies written `=` and `;` independently of the alias
parser, over the unchanged identifier and RHS type delegates. Its `_iff`
theorem composes with the existing generalized prefix and file theorems. Inline
modules still supply the closing brace start as child EOF. Legacy projection
fails if it encounters an alias at any depth. Default item, function, local
block, extern and Cell entries are unchanged. Required/defined associated
types use their own carriers and delegates; a free alias does not add an
associated default, inherent associated type, or foreign opaque type.

Only nongeneric headers without a `where` clause are admitted. The existing
generic delegate does not parse parameter defaults, and the existing `where`
delegate stops at a brace, semicolon or EOF rather than before `=`. A partial
generic/`where` family was not added. Stable generic aliases (including legal
parameter defaults) and the pre-`=` `where` form remain open, as do local
aliases and RHS types outside the existing type grammar. Post-RHS `where`,
colon bounds on the alias name, and body-less free aliases may pass root parse
but are rejected by the pinned compiler before analysis.

`python3 docs/projects/rust-free-type-alias-probe.py` compares the three phases
of the #6113 Rust 1.85.0 Edition 2024 pin against the pinned
[Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/type-aliases.md).
It sets `RUSTC_BOOTSTRAP=1` only for `-Z` probes. The exact mixed fixture passes
root parse, while its unresolved attribute and elided reference lifetime fail
later. A built-in attribute and explicit lifetime make the stable companion
pass all three phases. No resolution, type checking, macro expansion or parity
with stable `proc_macro`, `syn` 2.0.98, or `proc-macro2` 1.0.107 is claimed.
This is a bounded prerequisite, not promotion of `RS-AST-01`.
