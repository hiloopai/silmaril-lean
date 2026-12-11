# Sail source typing for directed vectors

This is a static semantics for a small, explicitly ordered source language.
The primary guide is Gray, Sewell, Pulte, Flur and Norton-Wright,
[*The Sail instruction-set semantics specification language*](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf),
15 March 2017 (PDF SHA-256
`97d4361a8b3f40ec1d405525832ed7ad06f80be7143421ec3f246675bd800a49`).
The rules below describe the Lean fragment. They do not certify a Sail parser,
interpreter, compiler or architecture model.

## Using the interface

Import [`Silmaril.SSA.Sail.Source.Defs`](../../../../Silmaril/SSA/Sail/Source/Defs.lean)
for syntax and executable functions, or
[`Silmaril.SSA.Sail.Source.Thms`](../../../../Silmaril/SSA/Sail/Source/Thms.lean)
for the metatheory. The namespace is `Silmaril.Sail.Source`.

| Source objects | Interpretation |
| --- | --- |
| `NExp k`, `Dir`, `TyExpr k` | Separate grammars enforce the numeric, order and type kinds (§§4.2–4.4, 4.6). Only numeric parameters are open. |
| `Valuation k`, `Constraint k` | Assign integers to `Fin k`. Compute literals, variables, sums, differences and products. Test equality, inequality or finite membership (§4.2.3–4, including footnote 14). |
| `TyExpr.vector start len dir elem` | Resolve both numeric expressions and the element type. `Ty.vector shape elem` retains start, positive width and direction. Elements may themselves be vectors. |
| `TyExpr.bits dir len` | Canonically indexed vector of `.bit`. A scalar bit, Boolean and length-one vector are distinct. |
| `Expr k` | Raw terms with literals, locals, `sizeof`, singleton vectors, access, inclusive slice, concatenation and exact type ascription (§§4.1, 4.2.3, 5.6). |
| `Typed ρ Γ t` | Intrinsic terms with operand types and side conditions enforced by constructors. `erase` recovers the raw tree. |

Numeric parameters and term locals occupy separate scopes. `Γ : List Ty` uses
[`DeBruijn.At`](../../../../Silmaril/Prelude/DeBruijnTyped.lean), newest local first.
Only terms of singleton integer type `Ty.atom i` can supply an index. For
instance, `.sizeof n` has type `.atom (n.eval ρ)`. A local with that type works
too. Numeric subtraction is signed, so a negative length cannot wrap.
The model allows integer start labels and deliberately restricts lengths to
positive integers.

## Vector rules and versions

The manual specifies `vector<start, length, order, element>` (§4.1, pp. 10–11)
and addition of widths (§4.2.3, p. 16). The §4.2.1 example permits indices
0 through 5 for a length-five vector. We resolve that inconsistency using the
[15 March 2017 access and slice rules](https://github.com/rems-project/sail/blob/3519cfe79e70c805185eeec3df508534c73b5579/src/type_check.ml#L1250-L1326)
and [append rule](https://github.com/rems-project/sail/blob/3519cfe79e70c805185eeec3df508534c73b5579/src/type_check.ml#L1403-L1426),
before coercions. Write `s` for the start and `w` for the length.

| Order | Valid labels | Slice `i .. j` | Concatenation of lengths `m` and `n` |
| --- | --- | --- | --- |
| Increasing | `s ≤ i < s + w` | `i ≤ j`, start `i`, length `j − i + 1` | start 0, length `m + n` |
| Decreasing | `s − w < i ≤ s` | `i ≥ j`, start `i`, length `i − j + 1` | start `m + n − 1`, length `m + n` |

Both endpoints must be valid. `Shape.slice_width`, `slice_contains_iff` and
`slice_subset` justify the inclusive length and retained labels. Concatenation
requires the same direction and exactly equal element types, with no adjacency
requirement on input labels. Order describes vector indexing, independently of
memory endianness.

**Differences verified against Sail 2** at
`e9e7eb3180b84176272905fc5afa00f7efdd901d`.

* The [internal type constructors](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/ast_util.ml#L602-L604)
  distinguish `bitvector(n)` from `vector(n, t)`. Neither stores a start or
  order. [Initial checking](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/initial_check.ml#L170-L193)
  filters order kinds and maps numeric kinds to integers with a nonnegativity
  constraint for Nat. The [inhabitation check](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/type_check.ml#L823-L830)
  permits length zero.
* The [vector library](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/vector.sail#L48-L58)
  requires a default order and aliases `bits` to `bitvector`. Its
  [access and append signatures](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/vector.sail#L191-L237)
  distinguish plain access from bitvector access. The append and
  [subrange overloads](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/lib/vector.sail#L335-L356)
  listed there are bitvector-specific. The Lean rules for general vectors
  follow the older source.

## What the checker proves

* `resolve_iff` and `infer_iff` equate successful synthesis with the independent
  inductive judgments `Resolves` and `HasType`. `HasType.unique` gives uniqueness
  at a fixed valuation and resolved context.
* `check_iff` decides `ChecksAt ρ Δ e a`, including resolution of every local in
  `Δ : List (TyExpr k)` and the expected annotation `a`. This is complete for
  the displayed grammar with exact equality and a supplied valuation.
* `HasTypeUnder cs Δ e a` requires typing at **every** valuation satisfying all
  assumptions. `hasTypeUnder_iff` leaves this quantifier intact.
  `checkMembers_iff` decides it by exhaustion for one parameter and a single
  membership assumption (§14.1.2). Inconsistent assumptions, including empty
  membership, entail anything. Check satisfiability separately if needed.
* `Typed.erase_hasType` preserves typing and `Typed.erase_cast` shows that
  equality transport leaves syntax unchanged. `HasType.exists_typed` proves
  representability. The checker returns a type or Boolean, without constructing
  an intrinsic term.

[The example](../../../../Silmaril/SSA/Sail/Source/Examples/Defs.lean) appends a copy
of the first bit of a decreasing vector. The input has width `n`, the first
index is `n − 1`, and the intrinsic term transports the result from width
`n + 1` to `1 + n`. [`Examples.copyFirst_typed`](../../../../Silmaril/SSA/Sail/Source/Examples/Thms.lean)
discharges the obligation for all `n ≥ 1`. The same file checks positive and
negative cases, including nested vectors, shifted labels and ill-formed locals.

## Integration and remaining work

* The existing [pure dialect](../../../../Silmaril/SSA/Sail/Thms.lean) proves
  `Block.toLambdaSSA_hasType` and `Block.toLambdaSSA_eval_iff` for typed SSA
  blocks. Source shapes reuse its `Silmaril.Sail.BitVec.Width`.
  `Shape.dec_slice_iff` and `dec_slice_width` recover the bounds and width of
  `Rhs.extractLsb` for canonical decreasing inputs. A future lowering must
  account for retained labels and prove agreement on values.
* [SMT scripts](../../../../Silmaril/Logic/Smt/Defs.lean) distinguish assignment
  satisfaction from satisfiability. [Sorted UF and linear integer arithmetic](../../../../Silmaril/Logic/Smt/Uflia/Defs.lean)
  allows multiplication by a constant. Source products may be nonlinear.
  A future solver adapter needs a proved translation on its supported subset
  and evidence of entailment. No external solver answer enters a typing rule.
* Pattern checking can reuse `Shape`, `Ty` and the local context. The type and
  term grammars are closed. Adding record types or a binding form requires
  extending the judgments and their proofs or embedding this core in a larger
  language. This module does not implement either extension.
* Further static work includes exponentiation and abbreviations, integer
  ranges, empty and multi-element literals, updates, order/type polymorphism,
  implicit arguments, coercions, overloads, inference and flow-sensitive
  obligations (§§4–6, 14). Dynamic semantics and effectful constructs
  (§§4.5, 5, 9–10) need separate work. The existing
  [dependent interface](../../../../Silmaril/Machine/MemInterface/V2/Defs.lean),
  [interpreter](../../../../Silmaril/Machine/MemInterface/V2/Free/Thms.lean),
  [SC/TSO bridge](../../../../Silmaril/Machine/MemInterface/V2/X86/Bridge/Thms.lean)
  and [byte-memory dialect](../../../../Silmaril/Machine/MemInterface/V2/Sail/Thms.lean)
  remain independent of source typing.

## Verification

Run from the repository root with the pinned toolchain.

```sh
scripts/check-layout.sh
lake build --wfail +Silmaril.SSA.Sail.Source.Thms +Silmaril.SSA.Sail.Source.Examples.Thms
lake env leanchecker --fresh Silmaril.SSA.Sail.Source.Examples.Thms
```
