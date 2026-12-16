# Named syntax for Neel Krishnaswami’s calculi

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote the
intrinsically typed calculi, substitutions and translations in *ssa-v2*
(revision `80df7eaef18731316a51ccf036a32b6eb662b033`). Silmaril adds the
notation, elaboration API and example proofs below. They change none of his
typing rules.

The [SSA region guide](ssa-region-syntax.md) covers jumps, mutually
recursive blocks and ordinary SSA programs.
For MLIR-style `%` operands and typed operations in λ_iter and scalar
arithmetic, see the [block quotation guide](ssa-block-syntax.md).

## Write a term

Give Lean the expected type, then name the context entries you need in list
order. The first name stands for the head of the list. A quotation may leave
the tail unnamed, even when the tail is an abstract context.

```lean
import Silmaril.SSA.LabelSyntax.Defs

open SSA
open scoped Silmaril.SSA.LabelSyntax

variable {S : Sig} {Γ : Ctx S} {A B : S.Ty}

example : Tm S .pure (.prod A B :: Γ) (.prod B A) :=
  iter% [p] { let (x, y) := p; (y, x) }

example (f : S.EOp) : Reg S (S.esrc f :: Γ) (.arr (S.etrg f)) :=
  lab% [arg] [k] { let result := eop(f, arg); call(k, result) }

example {P : EEC.CTy S.Base} : EEC.Val S [] (.lolli P P) :=
  eecVal% [] { lin z => z }

example (T : EEC.RTy S.Base) : EEC.Cmp S [] (some T.toC) T.toC :=
  eec% [] [z] { loop [T, T] state := z; inl(state) }
```

The second bracket in `lab%` names the single stoup, the distinguished
computation variable. In `eec%` use `[]` for an empty stoup or `[z]` for
`some P`. In each language, `(e : A)` specifies the **object result type**.
For example, `(inl(()) : .sum .unit A)` supplies the other summand.
`embed(t)` inserts a Lean term in the current context. Move an open term
under a value binder explicitly with `embed(t.wk)`.

## Grammar

| Judgement | Body forms |
| --- | --- |
| All four | `name`, `(e)`, `(e : A)`, `embed(t)`, `(a, b)`, `let x := v; b`, `let (x, y) := v; b`, `case v of \| x => b \| y => c`, `abort(v)` |
| λ_iter and EEC values | `()`, `pop(p, v)`, `inl(v)`, `inr(v)` |
| λ_iter | `eop(f, a)`, `up(v)`, `loop x := a; b` |
| λ_lab and EEC computations | `top()`, `fst(k)`, `snd(k)`, `fun x => b`, `call(k, v)`, `slet k := a; b` |
| λ_lab | `let x := eop(f, v); r`, `fix k := a; b` |
| EEC values | `lin z => t`, `thunk(t)` |
| EEC computations | `lapp(v, t)`, `force(v)`, `()`, `let () := t; u`, `tens(v, t)`, `let ⟨x, z⟩ := t; u`, `inl(t)`, `inr(t)`, `match t with \| z => u \| w => r`, `absurd(t)`, `eop(f, v)`, `opl(f, v, k)`, `loop [T, U] z := a; b`, `fix [L, M] k := a; b` |

A λ_iter loop exits on `inl` and continues on `inr`. Both the loop and
`eop` require `.imp`. Use `up` to lift an existing pure term. λ_lab takes
pure λ_iter terms in data positions. Its effectful binding expands to
`LTm.op`. In EEC an ordinary `case` binds values and `match` binds stoups.
`()` in a computation is `Cmp.star`. The two explicit indices on an EEC
loop or fixed point give the input and output returner or label types
(`EEC.RTy` or `EEC.LTy`). Lean need not invert their `toC` maps.

## Scope and elaboration

* Names keep Lean macro scopes. Lookup selects the nearest matching binder
  in the relevant namespace. A value and a stoup can share a spelling.
  Duplicates in one input list or product pattern are errors.
* Each arm sees only its own binder. Product elimination puts `y` before
  `x` in the body context. A stoup binder replaces the old stoup.
  `let ()` clears it and `thunk` starts with an empty one.
* Lean resolves instruction symbols, type annotations and splices in the
  caller’s scope. A bare object name never falls back to a Lean variable.
  Each input name requires a context slot even when unused.

Under `Silmaril.SSA.LabelSyntax`, [`expand`](../../../Silmaril/SSA/LabelSyntax/Defs.lean)
takes a `Judgment`, two arrays of Lean identifiers and a `Body`
(``TSyntax `labelExpr``). It returns constructor syntax in `Lean.MacroM`.
`elaborate` also takes the expected `Lean.Expr` and returns an expression
in `Lean.Elab.Term.TermElabM`. The enclosing Lean elaborator resolves
remaining implicit arguments. The kernel checks the resulting terms.
The macros perform no evaluation, implicit context weakening or effect
inference beyond Lean’s ordinary type unification. The examples below check
particular expansions and substitutions. They do not prove a general
correctness theorem for the metaprogram.

## Source correspondence and checks

The section numbers refer to Krishnaswami’s *λ_iter, EEC with iteration, and
the label calculus* (`notes/lambda-iter-and-eec.md`).

| Quotation | Result in namespace `SSA` | Section and file under `lean/SSA/` |
| --- | --- | --- |
| `iter%` | `Tm S ε Γ A` | §§1.1–1.2 · `Iter/Syntax.lean` |
| `lab%` | `LTm S Γ L P`, including `Lbl` and `Reg` | §3.2 · `Lab/Syntax.lean` |
| `eecVal%`, `eec%` | `EEC.Val S Γ A`, `EEC.Cmp S Γ Δ P` | §§2.1–2.3 · `EEC/Syntax.lean` |

The [translation examples](../../../Silmaril/SSA/LabelSyntax/Translation/Thms.lean)
use each quotation as input to an existing translation and state its
result in the target language. The theorem names below are relative to
`Silmaril.SSA.LabelSyntax.Translation`.

| Source under `lean/SSA/` | Translation | Example theorems |
| --- | --- | --- |
| `Trans/Defs.lean` · §§4.2–4.3 | `Tm.C`, `LTm.D` | `cps_instruction`, `direct_instruction` |
| `Trans/Embed.lean` · §§3.1–3.2 | `LTm.toCmp`, `Tm.E`, `Tm.toVal` | `embed_label_instruction`, `embed_direct_instruction`, `embed_swap` |
| `EEC/Dual.lean` · §4.1 | `EEC.Cmp.dc`, `EEC.Val.dv` | `dual_loop`, `dual_projection` |

The notes credit J.-E. Ghalayini’s *Categorical Imperative Programming*,
Ghalayini and Krishnaswami’s
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2),
and Egger, Møgelberg and Simpson’s
[*Linear-use CPS translations in the Enriched Effect Calculus*](https://arxiv.org/abs/1209.4268v2).

Build the [examples and negative tests](../../../Silmaril/SSA/LabelSyntax/Thms.lean)
from the repository root.

```sh
lake --wfail build +Silmaril.SSA.LabelSyntax.Thms +Silmaril.SSA.LabelSyntax.Translation.Thms
```

To audit these proofs, import both modules and run the following commands.

```lean
#print axioms Silmaril.SSA.LabelSyntax.subst_loop
#print axioms Silmaril.SSA.LabelSyntax.ssubst_fix
#print axioms Silmaril.SSA.LabelSyntax.subst_tensor
#print axioms Silmaril.SSA.LabelSyntax.Translation.cps_instruction
#print axioms Silmaril.SSA.LabelSyntax.Translation.direct_instruction
#print axioms Silmaril.SSA.LabelSyntax.Translation.embed_label_instruction
#print axioms Silmaril.SSA.LabelSyntax.Translation.embed_direct_instruction
#print axioms Silmaril.SSA.LabelSyntax.Translation.embed_swap
#print axioms Silmaril.SSA.LabelSyntax.Translation.dual_loop
#print axioms Silmaril.SSA.LabelSyntax.Translation.dual_projection
```
