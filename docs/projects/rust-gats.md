# Selected Rust generic associated types

`Grammar.parseGatItem` is an opt-in whole-source parser for one selected trait or
positive trait impl. `parseGatItemPrefix`, `parseGatBodyPrefix` and
`parseGatMemberPrefix` leave the exact suffix. The ordered body reuses the existing
attribute and member sequence, with the closing brace's start byte as child EOF.
Only a written unraw `type Name<…>` commits to the GAT production; other members
use the ordinary associated member delegate. Mode-indexed tails retain:

- Trait: written generic parameters, optional `: Bounds` followed by optional
  `where`, then `;`. No assignment.
- Positive trait impl: written generic parameters, a required `=` and RHS type,
  optional `where` **after** the RHS, then `;`. No declaration-style bounds after
  the generic list. `==` and `=>` are not assignment; adjacent `=&` is allowed.

The header, generic bounds, where predicates and RHS have the existing delegates'
limits. The parser is independent of lowering, type checking, quotations, and the
legacy and generalized File entry points. No Rust Reference or Syn parity is
claimed. `Grammar.Gat.Thms` gives exact successful member and grouped-body
correspondence, not diagnostic parity with rustc. The paired Lean fixtures specify
full ASTs, spans, attributes, member order, full consumption, and untouched
siblings; failure examples check committed errors and child EOF.

## Pin and exclusions

[Reference source](https://github.com/rust-lang/reference/tree/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items)
(`associated-items.md`, `generics.md`, `traits.md`, `implementations.md`): Rust
1.85.0 Edition 2024 (`4d91de4e48198da2e33413efdcd9cd2cc0c46688`). The probe uses
`-Zparse-crate-root-only`, `-Zno-analysis` (bootstrap only for these two), and
stable metadata, then `syn` 2.0.98 full source with `proc-macro2` 1.0.107. With those
Cargo dependencies available locally, run `python3 docs/projects/rust-gats-probe.py`.
The positive source pairs a generic trait with its positive impl and a named-field
struct scaffold; the Lean whole-input parser reads the two associated items
separately, not as a new file grammar.

Rust accepts pre-`=` and dual-position impl `where` with a deprecation warning;
this profile and pinned Syn exclude them. Associated type/const **parameter**
defaults parse but are context-disallowed on this pin. A trait-associated **RHS**
default and inherent associated types parse and fail stable metadata with E0658.
Positive impl members without an assignment or with declaration-style colon
bounds fail before analysis. Syn can represent some of these forms (including
verbatim impl members); that does not establish stable admission. General HRTB
bounds, richer generic arguments, specialization, inherent or negative impls,
receivers, unsafe heads, and supertrait heads are not added here. The parser does
not decide obligations, required semantic bounds, or equality of declarations
and assignments. No matrix change or RS-AST-01 promotion follows from this slice.
