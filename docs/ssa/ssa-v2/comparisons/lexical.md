# Lexical SSA equations and loop structure

**Neel Krishnaswami**, *λ_SSA, ordinary SSA, and the label calculus*,
`notes/ssa.md` §§1–2.7 and §5 point 3, *ssa-v2*
`80df7eaef18731316a51ccf036a32b6eb662b033` ([notice][notice]).
**Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*, v2](https://arxiv.org/abs/2411.09347v2),
Figures 8–20. The [checklist](../sequential.md#lexical) separates the
forward rule comparison from the converse.

Krishnaswami’s [port][port] proves equations in `SSA.Rgn.Eqv`, defined by
λ_lab derivability after translation. [LexEquations][e3] independently
presents the two-effect paper rules. New proofs below are in
[`SSA.LexicalComparison`][api]. Names in the table omit the `SSA` prefix.

## Scope and translation

| Claim | Interpretation and evidence |
|---|---|
| §§1–2.1, Figures 8–10 | The paper has effect joins, monotone instruction sets and annotated slots. The lexical restriction identifies every nonbottom effect with the upper bound, takes all slots at bottom and fixes each instruction’s endpoints. [`Sig`, `Tm`][iter] distinguish `POp` and `EOp`. Subsumption is `up`. Pure terms are λ_lab values. The port also permits expression loops. `paper_iff_no_iter` characterizes `Fragment.paper.fits` at either bound. `IsPaper` tests expressions throughout a region. |
| §1.2 scope and §1.4 strict form | `Rgn.br` requires a pure argument. A block sees the ambient variables and its parameter, never the entry’s local bindings. [`ScopedRegion.values`, `Images.Typed.region`][slots] distinguish the all-value context from annotated substitution. Changing annotations can break terminal equality. Strict normalization, erasure, dominance and equality up to typed reordering belong to the [ordinary comparison](../sequential.md#ordinary). |
| §2.2 (Rec) | [Records][rec] start at `top` and add a product with an argument arrow. Projection β, extensionality and η are `LEqv.proj_rcd`, `rcd_ext`, `rcd_proj`. `proj_cat_appL/appR` select the local/outer component. `proj_rstr` allows any type-preserving map, including contraction. The equations need no purity premise. `LTm.Pure.proj/rcd/rstr/cat` **preserve** purity. Unconditional purity fails by `Examples.projection_not_pure`. |
| §§2.2–2.3 (E1) | [`Rgn.tr`][syntax] has result `Reg S Γ (lty L)`. Branch applies a projection, lets and case sequence by `Tm.C`, where extends the exits by a joint fix. `Tm.C_pure` gives substitution. `Rgn.tr_wh` and `LEqv.proj_whBody` eliminate administrative stoup lets. `Rgn.tr_abort` validates a self-loop with an argument of empty type for any exits. |
| §2.3 (W1–W3) | [`LEqv.liftRcd_ssubst_cat`, `whFix_liftRcd`, `wh_ssubst`][where] lift an arbitrary change of exits by identity on the group, commute it through the fix by naturality, then through the whole where. Under block parameters the lifted record is weakened. |
| §2.3 (E2a–c) | [`Rgn.tr_subst₁`, `tr_subst`, `tr_lsubst`, `tr_lren`][subst] commute translation with single/simultaneous **pure** value substitution, substitution of parameterized regions for labels, and contravariant record restriction. `LSubst.tr_up` handles capture. [`tr_lren_of_lsubst`][extra] recovers (c) from forwarding in (b). |
| §2.4 congruence and semantics | `Rgn.Eqv` has equivalence, where congruence and `ren/subst/lren/lsubst`, the last allowing pointwise equivalent replacements. `LexEquations.inherited_br/let/letpair/case` compare expressions at the common upper bound. `Rgn.Eqv.iff_interp` and [`inherited_iff_freyd`][sem] characterize it by **all** interpretations over small distributive cartesian bases, indexed and unindexed respectively. Soundness holds at arbitrary universes. |

### One loop per where

The literal count in §2.4 fails on syntax trees.
[`Examples.twoLabels_depths`][examples] has one group and two reachable
local labels. `LTm.cat` copies the fix into both projections, so
`r.tr.D` contains two `iter` nodes. A count of executed iterations is a
different question.

[`sharedCat_eqv`, `lower_eqv`, `lower_depths`][loops] give the corrected
local Böhm–Jacopini result. Bind the pair of exits and local record once.
Dispatch on the sum of parameter types. The entry runs before the loop,
and only the block bodies run inside it. On `IsPaper` inputs the list of
syntactic depths agrees exactly, even for empty or unreachable groups.
`inherited_iff_lower` and `interp_lower` work on the entire port grammar.

## Fix and where laws

Label lists are newest first. `Ren.assocInv N₂` maps
`N₂ ++ (N₁ ++ L)` to `(N₂ ++ N₁) ++ L`. Under another group,
`Ren.appLift` fixes its labels. [`targets_iff`][targets] proves that
checking every branch against the image of a renaming is equivalent to
syntactic retyping. With `Ren.appR N₂` this excludes precisely the
dropped labels, even in unused nested blocks (`Examples.hiddenJump_rejected`).

| Claim | Premise and result |
|---|---|
| §2.5 Dead, Bekić, Dinat | [`LEqv.fix_dead`, `fix_bekic`, `fix_dinat`][fix] discard a second component ignored by the first, solve joint recursion by nested fixes, and rotate mutual feedback. Derived using fix β, naturality, diagonal and pure uniformity. No uniqueness of fixed points is assumed. |
| §2.6 U, NR, Pres | [`LEqv.proj_whFix`, `whFix_nr`, `whFix_pres`][where] unfold one component, remove recursion when all blocks factor through the exits, and change the recursion state via a **pure** presentation satisfying the component equations. `whFix_restrict` supplies NR from the syntactic test. |
| Dist, Perm | [`Rgn.wh_let`, `wh_letpair`, `wh_case`, `wh_nil`][laws] weaken blocks past fresh binders or remove an empty group. `LEqv.whFix_perm` and `Rgn.wh_perm` permit any map with a section, even duplicated labels. External exits stay fixed. |
| BW, BW-rec | `Rgn.wh_bekic` nests the second group in the entry and every first-group block. [`LEqv.whFix_bekic`][bekic] concatenates the first solution with the second instantiated at it. Both groups may jump anywhere. |
| DW, Fuse a/b/b′, DC1 | [`wh_dead_restrict`, `wh_fuse_a_restrict`, `wh_fuse_b_restrict`, `wh_dc1_restrict`][targets] require avoidance by the entry, first group, entry, or both, respectively. [Fuse b′][extra] additionally excludes jumps by siblings and capture of the distinguished parameter. `LEqv.whFix_dc1` needs avoidance only by the retained blocks. The removed group is unrestricted. |

## Forward rules and the converse

* **(E3), expressions.** `LexEquations.ExprEq.sound` sends Figures 14–16
  to λ_iter. Equivalence, congruence, initiality, pure terminal and let β,
  let η and commuting conversions, pair and sum β/η/bind are covered.
  Pure and effectful instruction congruence follow from let rules.
* **(E3), regions.** `RegionEq.sound` sends Figures 17–20 to inherited
  equality. The [rule index][e3] matches every generator, including both
  let arities, case, initiality, local/external CFG β and substitution η.
  Codiagonal is singleton in `RegionRule` and group-sized in `Rgn.codiag`.
  Uniformity requires a pure map and a proof in the same theory.
  Dinaturality extends substitutions by identity on external exits.
* **§5 point 3, regions.** [`LexicalReflection.region_iff_inherited`][reflection]
  proves the converse for every pair of `IsPaper` regions. Quotation via
  λ_iter lifts λ_lab equations. Packing and dispatch recover each original
  exit. `readback_iff_lab` and `readback_tr` discharge both obligations
  in `reflection_iff`. The result also yields group codiagonal.
* **§5 point 3, expressions.** [`ExpressionReflection.paper_iff`][expr]
  proves standalone conservativity for all loop-free computations.
  `value_iff` restricts the entire derivation to pure syntax on pure
  endpoints. `separate` witnesses inequivalence by a total action-tree
  interpretation and an input. These results require no extra rule
  and no restriction on instruction symbols or base types.
* **Comparison with weaker systems.** Direct [paper derivations][paper]
  establish Dist and DW by CFG η and external β. In particular
  `Examples.entry_paper` equates the exact two-label requests separated
  by the [native relation][native] in `NativeEquations.Entry.separation`.

## Public client

```lean
import Silmaril.SSA.LexicalComparison.Thms
open SSA SSA.LexEquations SSA.LexicalComparison

example {S : Sig} {Γ L N : Ctx S} (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N)
    (hp : IsPaper (.wh N r W)) (h : Targets r (Ren.appR N)) :
    Eqv (lower (.wh N r W)) (lower (restrict r (Ren.appR N) h)) :=
  inherited_iff_lower.mp (paper_wh_dead_restrict r W h hp).sound
```

```bash
lake build --wfail +Silmaril.SSA.LexicalComparison.Examples
find Silmaril/{,Proofs/}SSA/LexicalComparison -name '*.lean' |
  sed 's/\.lean$//;s|/|.|g' |
  lake env xargs -I@ env SILMARIL_REPLAY_MODULE=@ lean tools/compiler-explorer/Replay.lean
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../../../../../Silmaril/SSA/Krishnaswami/Lex
[iter]: ../../../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Defs.lean
[rec]: ../../../../../Silmaril/SSA/Krishnaswami/Lab/Record
[syntax]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/Syntax/Thms.lean
[where]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/Where
[subst]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/Subst/Thms.lean
[fix]: ../../../../../Silmaril/SSA/Krishnaswami/Lab/Fix
[laws]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/WhereLaws/Thms.lean
[bekic]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/Bekic/Thms.lean
[api]: ../../../../../Silmaril/SSA/LexicalComparison/Thms.lean
[targets]: ../../../../../Silmaril/SSA/LexicalComparison/Targets/Thms.lean
[loops]: ../../../../../Silmaril/SSA/LexicalComparison/Loops/Thms.lean
[sem]: ../../../../../Silmaril/SSA/LexicalComparison/Semantics/Thms.lean
[paper]: ../../../../../Silmaril/SSA/LexicalComparison/Paper/Thms.lean
[examples]: ../../../../../Silmaril/SSA/LexicalComparison/Examples.lean
[slots]: ../../ssa-lex-equations.md#substitution-and-rewriting
[e3]: ../../ssa-lex-equations.md#rule-correspondence
[extra]: ../../ssa-reorder.md#lexical-additions
[native]: ../../ssa-native-equations.md
[reflection]: ../../ssa-lexical-reflection.md
[expr]: ../../ssa-expression-reflection.md
