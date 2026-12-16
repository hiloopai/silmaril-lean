# Neel Krishnaswami’s lexical SSA equations

**Neel Krishnaswami** wrote *ssa-v2*, including the λ_iter and λ_lab theories,
the lexical SSA translations, the region laws and the relational model used
here. The pinned revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) and the
[coverage ledger](../ssa-v2/sequential.md#lexical).
The equations come from **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
Figures 14–20. Krishnaswami relates these to λ_iter and λ_lab in
`notes/ssa.md` §§1.3, 2.1, 2.7–2.8 and §5 points 3–4.

This extension proves (E3) by induction on independent derivations. It also
proves substitution and rewriting results, characterizes inherited equality,
and proves the unextended converse for pure computations on finite inputs.
**The general converse for the paper’s region equations remains open.**

Import [`Silmaril.SSA.LexEquations.Thms`](../../../Silmaril/SSA/LexEquations/Thms.lean)
or one of its component headers. New names below are in `SSA.LexEquations`.
The pinned modules and names under `SSA` are unchanged.

## Which equality to use

| Judgment | Terms and proof rules |
|---|---|
| `ValueEq v w` | `ExprEq .value v.up w.up`. Every intermediate expression is free of effectful instructions and iteration. |
| `ExprEq .paper a b` | Figures 14–16 at the upper effect bound. Both sorts of instruction are available. No expression contains `iter`. |
| `ExprEq .iter a b` | The same rules plus iteration congruence, binding, unfolding, naturality, codiagonal and uniformity. |
| `RegionEq r s` | Figures 17–20. Each intermediate region satisfies `IsPaper`. Recursive where-blocks are allowed. |
| `SSA.Rgn.Eqv r s` | Inherited equality, defined by `SSA.LEqv r.tr s.tr`. |

The lexical assumptions are those of §2.1. Variables denote values, effects
have two bounds and instruction endpoints have fixed types. `widen` views a
term at the upper bound. Region congruence can compare scrutinees elaborated
at different bounds. `C_widen` proves that subsumption leaves the continuation
translation unchanged. `ExprEq.weaken` embeds a bottom-bound derivation in the
upper paper bound. Branches still require intrinsically pure arguments.

`ExprRule` and `RegionRule` describe rule shapes over the full port grammars.
Use `ExprEq.step` or `RegionEq.step` with admissibility proofs for both
endpoints. `ExprEq.endpoints` and `RegionEq.endpoints` apply at any node,
including the intermediate judgment of transitivity. Uniformity takes a
recursive proof **in the same theory**. `ExprEq.sound` and `RegionEq.sound`
send these derivations to `SSA.Eqv` and `SSA.Rgn.Eqv`, respectively.

## Rule correspondence

The [expression rules](../../../Silmaril/SSA/LexEquations/Expression/Defs.lean)
reuse the intrinsic signatures from `lean/SSA/Iter/Eqv.lean` and
`lean/SSA/Iter/Derived.lean`. The [region rules](../../../Silmaril/SSA/LexEquations/Region/Defs.lean)
reuse `lean/SSA/Lex/Rules.lean`, `RulesFix.lean`, `RulesUni.lean` and
`WhereEqv.lean`. A name in the table is a constructor unless marked as derived.

| Figure and paper rules | Lean names |
|---|---|
| 14. Equivalence and constructor congruence | `ExprEq.refl`, `symm`, `trans`, `let_congr`, `pair_congr`, `letpair_congr`, `inl_congr`, `inr_congr`, `case_congr`, `abort_congr` |
| 14. Initial, terminal | `ExprRule.initial`, `terminal`. Derived `ExprEq.initial_of_pure` uses any pure term of type 0. |
| 15. Unary let β, η, op, let₁, let₂, abort, case | `ExprRule.let_beta`, `let_eta`, `let_pop_bind` / `let_eop_bind`, `let_assoc`, `let_pair_assoc`, `let_abort_bind`, `let_case` |
| 16. Binary let pair, η, bind | `ExprRule.pair_beta`, `pair_eta`, `letpair_bind` |
| 16. Case inl, inr, η, bind | `ExprRule.case_beta_l`, `case_beta_r`, `case_eta`, `case_bind` |
| 17. Equivalence, let₁, let₂, case, cfg, initial | `RegionEq.refl`, `symm`, `trans`, `let_congr`, `letpair_congr`, `case_congr`, `wh_congr`, `RegionRule.initial` |
| 18. Unary let β, op, let₁, let₂, case, abort | `RegionRule.let_beta`, `let_pop` / `let_op`, `let_let`, `let_letpair`, `let_case`, `let_abort` |
| 19. Binary let and case | `RegionRule.letpair_pair`, `letpair_bind`, `case_inl`, `case_inr`, `case_bind` |
| 20. CFG β₁, β₂, η, codiag, uni, dinat | `RegionRule.cfg_beta₁`, `cfg_beta₂`, `cfg_eta`, `codiag`, `RegionEq.uni`, `RegionRule.dinat` |

Codiagonal uses the paper’s single recursive label. Krishnaswami’s
`SSA.Rgn.codiag` proves the inherited law for arbitrary groups. Dinaturality
uses §2.7’s extension by identity on external exits and permits the substituted
blocks to use them. Contexts and labels are newest first. Pair components
evaluate left to right. Renamings under binders keep the original variables
in scope.

The intrinsic signatures resolve several printing errors in v2. Figure 14’s
pair conclusion changes both components. In Figures 15 and 18, β substitutes
the bound expression into the body. Figure 15’s let₁-let₂ binds the second
factor at its own type, let₁-abort aborts the empty operand, and let₁-case
allows the continuation its own result type. Figure 20’s uniformity conclusion
binds the block with body `t`. These readings follow the surrounding prose
and `notes/ssa.md` §§1.3 and 2.7.

The new proofs derive `ExprEq.pop_congr` and `eop_congr` using let η and
let₁-op. Pair and sum binding follow by η expansion and β. `ExprEq.init`
pulls an impure empty computation out before using the initial rule.
`RegionEq.br_congr` uses pure let β twice. For example, an expression proof
can be used at an exit and then sent directly to λ_lab.

```lean
import Silmaril.SSA.LexEquations.Thms

open SSA SSA.LexEquations

example {S : Sig} {Γ L : Ctx S} {A : S.Ty}
    (x : Var L A) {v w : Tm S .pure Γ A} (h : ValueEq v w) :
    LEqv (Rgn.br x v).tr (Rgn.br x w).tr :=
  (RegionEq.br_congr x h.weaken).sound
```

## Substitution and rewriting

* `ExprEq.subst` and [`RegionEq.subst`](../../../Silmaril/SSA/LexEquations/Closure/Thms.lean)
  substitute values into whole derivations, including the premise of uniformity.
  `ExprEq.beta` and `RegionEq.beta` expose the single-binder case.
* [`Bounds`, `Scoped`, `ScopedRegion` and `Images`](../../../Silmaril/SSA/LexEquations/Substitution/Defs.lean)
  restore slot annotations on the port’s typed syntax. A pure occurrence can
  only refer to a bottom-annotated slot. An upper-bound occurrence may refer
  to either. Fresh local variables and block parameters are always values.
  `Images.Typed.term`, `region`, `comp` and `labels` prove the two-effect
  typing statements of Lemma 3.2. `Images.term_ofSubst` and `region_ofSubst`
  recover the port’s substitution on pure images.
* `Images.Agree` gives syntactic rewriting of pointwise equal images in
  an expression, region, substitution or label family. For paper proofs
  the template and images must respect the fragment. The target equalities
  use the lexical, all-value context. The independent graded expression
  API [`Source.Eqv.subst_typed`](../../../Silmaril/SSA/Isotope/LetIter/PaperExpression/Source/Equations/Thms.lean)
  also substitutes through equations *derived under annotations*.
* [`Images.DenoteEq.term`, `comp`, `region`, `labels`](../../../Silmaril/SSA/LexEquations/Rewriting/Thms.lean)
  prove Theorem 5.9(a–d) in a single indexed Elgot Freyd interpretation of
  the lexical calculus. They compare computation denotations and require
  no faithfulness of the pure embedding. `Images.denote` evaluates the
  variable tuple oldest first. The label result compares the entire record.

[Checked examples](../../../Silmaril/SSA/LexEquations/Examples/Thms.lean)
show why the distinctions matter. `Examples.rejected_branch` rules out an
impure branch argument. `substitution_breaks_terminal` shows that changing
the annotation after proving an equation can invalidate it.
`substitution_differs_from_let` separates substitution at an unused slot
from executing the image once. Both inequations use the interpretation in
`lean/SSA/Model/Consistent.lean`. Theorem 5.10 concerns composition under
a purity condition. The substitution API does not assert unrestricted
composition of denotations.

## Reflection

* `ExprEq.iter_iff` reconstructs every λ_iter derivation with the six
  iteration rules enabled. [`inherited_iff_code`](../../../Silmaril/SSA/LexEquations/Reflection/Thms.lean)
  identifies inherited equality exactly with this relation on `r.tr.D`
  and `s.tr.D`, using `lean/SSA/Trans/Equivalence.lean`.
* `readback_paper`, `tr_readback`, `readback_iff` and `exists_paper`
  refine `lean/SSA/Lex/Back.lean`. Every inherited class has an
  expression-iteration-free representative. At a given interface,
  `reflection_iff` proves that full paper reflection is equivalent to
  two properties together. Readback must preserve λ_lab proofs into
  `RegionEq`, and reading back a translated paper region must give a
  `RegionEq` proof to the original. The existing round trip proves
  inherited equality.
* [`finite_value_iff` and `PureTree.inherited_iff`](../../../Silmaril/SSA/LexEquations/Finite/Thms.lean)
  prove the unextended converse on pure expressions and regions built
  from pure lets, destructuring, cases and branches. They require
  `IsEmpty S.POp` and `FiniteCtx Γ`. The latter covers inputs built from
  0, 1, products and sums. Arbitrary effectful instructions remain
  available in the larger proof system. There is no restriction on exits.
* The proof splits input variables in the paper theory, normalizes closed
  instances, and separates constructor results using projections and
  Krishnaswami’s relational model. `D_br` computes the exit tag even
  when labels have repeated argument types. [`returns_reflection`](../../../Silmaril/SSA/LexEquations/Normal/Thms.lean)
  also covers closed CFGs with paper proofs reducing both sides to returns.
  `RegionEq.of_closed` reduces equality over finite inputs to all closing
  instances even for recursive CFGs.

These results do not prove general conservativity over effectful expressions
or recursive regions. They do not identify the paper’s Figure 34 semantics
with the inherited semantics or compare the two full model classes.

## Check the development

```sh
lake --wfail build +Silmaril.SSA.LexEquations.Thms
lake env leanchecker Silmaril.Proofs.SSA.LexEquations.Finite
```

The [proof modules](../../../Silmaril/Proofs/SSA/LexEquations) contain the
longer proofs. Use `#print axioms SSA.LexEquations.RegionEq.sound` or
`#print axioms SSA.LexEquations.PureTree.inherited_iff` to inspect dependencies.
