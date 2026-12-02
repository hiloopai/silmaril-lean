# Selected Rust supertraits

`Grammar.parseSupertrait` parses one complete source trait with a written
supertrait colon. `parseSupertraitTrees` is its grouped whole-input counterpart;
`parseSupertraitPrefix` leaves the original sibling suffix. All three live in
`Silmaril.Languages.Rust.Grammar.Supertrait.Defs`. They do not change `Item`, the
existing `TraitItem` or `GenericTraitItem`, any ordered item entry, or any File
or local parser. The selected carrier cannot be used as a legacy trait by
implicitly erasing its supertraits.

The admitted order is decoration, unraw `trait`, name, optional shared generic
parameters, `:`, shared path/lifetime bounds, optional shared `where`, then
one ordered trait brace body. The bounds stop before `where` or the braces;
empty bounds and a trailing plus are retained as written. In the body the
existing functions, required associated types, selected consts and macros
keep exact order and decoration. The body parser uses the closing brace start
as child EOF; full input uses the original grouped EOF. Errors from the
committed bounds/header/body are not retried with a different item parser.

`SupertraitPrefix` composes exact decoration, identifier, generic, bounds and
where delegates with the independent `CheckedOrderedAssociatedBody` relation.
The `_iff` theorems check the grouped prefix and whole-input results; they do
not independently reprove the shared generic/type delegates or lexer. The
frontend fixtures check exact AST/spans and suffix, `::` versus `:`, malformed
bounds and members, child and outer EOF, and unchanged default rejection.

This is shape-only. There is no trait resolution, object safety, implied-bound,
legality, lowering, or `syn` API parity claim. Bounds remain as the existing
shared delegate represents them (including written `?` where that delegate
admits it, not a semantic validation). It does not add defaulted parameters,
lifetime/const path arguments, higher-ranked general bounds, GATs, receivers,
unsafe trait heads, `dyn` or `impl Trait`. Free, associated and foreign type
forms remain separate and no unstable form was added. No lowering path or
quotation/Cell relation module imports this selected grammar.

Run `python3 docs/projects/rust-supertraits-probe.py` for the #6113 pinned
Rust 1.85.0 Edition 2024 phase comparison. `RUSTC_BOOTSTRAP=1` is used only for
`-Z`; metadata includes resolution and validation. The exact mixed source
passes root parse; a companion that resolves the attribute and bound names
passes metadata as well. The pinned [Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/traits.md)
and [`syn` 2.0.98 `ItemTrait`](https://github.com/dtolnay/syn/blob/2.0.98/src/item.rs)
provide shape references, not API equivalence claims. The stable `proc_macro`
and `proc-macro2` 1.0.107 pins are unchanged. This is one prerequisite, not
RS-AST-01 promotion.
