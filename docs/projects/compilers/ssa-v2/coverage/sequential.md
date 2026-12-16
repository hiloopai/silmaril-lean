# Sequential claims beyond the theorem lists

[**Neel Krishnaswami**][notice] wrote *ssa-v2*. At
`80df7eaef18731316a51ccf036a32b6eb662b033`, **P** is `notes/proofs.md`,
**N** is `notes/lambda-iter-and-eec.md` and **S** is `notes/ssa.md`.
For the paper calculus see [Jad Ghalayini and Neel Krishnaswami,
*The Denotational Semantics of SSA*][papers]. The [sequential index][index]
and [acceptance tests][acceptance] link the original proofs and earlier
extensions. Two additional results below change how to read the prose.
Neither changes the port.

## How much iteration do the translations need?

**P §§1.6, 3, 5.4 (1137–1141), N §5.5 (1167–1169).** The original
[Theorems A and B][denot] take an indexed Elgot Freyd category. The
remarks claim less. Fix a cartesian distributive base and an indexed
Freyd category `K`. Allow any feedback operator commuting with pure
changes of the parameter (F5). The new [Reindexing API][reindex] has three parts.

* `Operations.direct_D` for regions and labels, including the extra
  input of a label. Decoding preserves denotation.
* `Operations.control_C` with either term grade and **any** continuation.
  CPS denotes sequencing the direct result into that continuation.
* `direct_D_C` and `control_C_D` with dispatch at the given exit record,
  including the empty record.

Supply pure symbols via `values`, effectful symbols and feedback via
`Operations`. The auxiliary singleton computation type only allows reuse
of the port's pure interpreter. Both computations take place in `K`.
`direct_original` and `control_original` recover the port. For an ordinary
Freyd category, `carry_square` and `ofUniform` derive (F5) from uniformity
by carrying the parameter on feedback. `ofUniform_original` recovers the
original construction.

This weakens the **translation** theorems. In the [relational example][weaker],
a loop always returns the empty set. It satisfies (F5) but violates
unfolding even on a body that exits immediately (`noExit_not_fix`).
Soundness for the loop equations still needs additional laws.

## Which lexical forms come back unchanged?

**S §§1.4, 2.8 (1013–1032), N §4.2.** [Krishnaswami's (B1–3)][back]
use the original family of blocks indexed by leaves. (B2) substitutes
the flattened exit record and recovers a region, each projected leaf
and the whole record by equations. (B3) renames exit positions back
and gives inherited equality for every region.

The stronger remark after (B3) about non-variable atomic lets has
**two exceptions**. Both right-hand sides pass the [Figure 23 test][atoms].

* Unit is substituted even when its binder is used. `round_unit`
  turns a closed binding followed by a jump into a bare jump.
* Aborting a variable discards the continuation. `round_abort` recovers
  the one-block encoding of abort at either grade, for any continuation.

The new [Verbatim API][verbatim] proves both syntax inequalities and
`round_eq` on `Kept`. It permits jumps with any pure argument, calls,
pairs and injections on variables, and destructuring and cases on
variables. Use the least grade on the bindings and scrutinees. CPS also
substitutes a variable RHS. The fragment is sufficient for literal
equality. It does not characterize all fixed points of the composite.

## Bounds on the other assertions

The linked comparisons give the rule-by-rule evidence. Section ranges
below group the mathematical claims, including qualifications outside
the displayed theorems.

* **P §§0–3, N §§1–3, 6.** [Foundations][found] and [calculi][trans]
  distinguish laws supplied as data from derived laws. The Freyd/indexed
  inverses keep the base fixed. Centrality is for pure maps. Strength is
  explicit. Pair-let associativity is a generator. Its use in decoding
  proves no independence claim. Pure terms enter λ_iter equations by
  subsumption. In EEC† a thunk needs an empty stoup and linear abstraction
  binds its own. The data grammar excludes all linear function types.
  Excluding just the abbreviation `U` would still allow stored procedures.
* **P §§4–7, 9.1–9.2, N §§3–4.** [Translations][trans] distinguish
  literal value substitution through D, equational substitution through C
  and reversed sequencing at the stoup. `Eqv.iff_C` tests a returning
  continuation. `LEqv.iff_D` covers both judgments. Completeness transfers
  over the same family of interpretations. In EEC† renaming stability
  suffices for substitution of equals. Duality transports the uniformity
  conditions. Reversed stoup substitution, double dual and CPS of E
  hold by equations for any side condition. The literal reading of
  P §0.3(5) fails even with a stoup. With an empty stoup insert unit
  elimination. Duality [preserves syntactic purity in one direction][purity].
  Factorial illustrates tag elimination with uninterpreted arithmetic.
  The linear CPS bound counts syntax with sharing, excluding index sizes.
* **P §§8–11, N §§5, 7.** [Model and quotient proofs][found] use two
  independent instruction assignments. Soundness needs both uniformity
  conditions. Syntactic purity suffices even for the [purity lemma without
  iteration][puremodel]. Allowing arbitrary linear application breaks it.
  The Set construction identifies free objects up to isomorphism. The
  list-monoid example refutes the proposed evaluation for arbitrary
  answers. Injection separation needs a signature hypothesis.
  [Term-model witnesses][acceptance] correct the blanket exclusion of
  Kleisli models in P §9.5. The completeness equivalences quantify over
  small Freyd models of the two fragments. They leave full EEC† and
  arbitrary-base monadic completeness separate. The earlier conjectures
  about duality and CPS in N §7 are superseded. Graded effects,
  higher-order instructions and a linear data context are design questions.
* **S §§1–2, §5 items 2–5.** [Lexical laws][lex] retain pure branch
  arguments, pure state maps and a commuting equation for uniformity.
  Record operations preserve purity of their operands. Concatenation can
  copy a fix before D decodes it. The one-loop count uses shared
  lowering. The [shared inverse][sharing] also avoids copying groups per
  leaf. Both directions of (E3) hold under the two-effect, pure-slot
  restriction at endpoints without expression loops. Comparing the paper's
  Figure 34 denotation or extending to impure slots is a separate
  question. S §2.7 describes sufficient proof steps. The external
  CFG β proof below uses only stoup-let β and record projection.
* **S §§3–5.** [Ordinary SSA][ord] and [nesting][nest] distinguish
  syntactic edges from permissions and feasibility. The loop, unreachable
  fork and invalid intermediate tree test different hypotheses. The
  nesting converse needs consistent interfaces, local freshness and
  reachability. (R3) prunes first and needs no reachability hypothesis.
  The printed collection algorithm needs normal input for totality and
  has overlapping case clauses. Equality survives either choice.
  Reordering compares named blocks and their types. Dead pure bindings
  require non-use below the binder. Effectful bindings can remain
  observable with unused results. Parameter removal also changes jumps.
  The global single-loop proof suggested in §4.3 and higher-order scope
  in §5 are proposals. [Typed closure conversion][closure] treats a
  particular higher-order language.

## Reproduce

```bash
a=Silmaril.SSA.CalculiTranslations.Reindexing.Checks
b=Silmaril.SSA.SSASharing.Verbatim.Checks
make check CHECK_TARGETS="+$a +$b"
lake env leanchecker --fresh "$a"
lake env leanchecker --fresh "$b"
```

Run the following as `lake env lean -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.SSASharing.Verbatim.Thms
import Silmaril.SSA.CalculiTranslations.Reindexing.Thms

open SSA SSA.Sharing.Verbatim
variable {S : Sig} {Γ L N : Ctx S} {A : S.Ty}

example (ℓ : Var L A) (a : Tm S .pure Γ A) (W : Blocks S Γ L N) :
    Rgn.Eqv (.wh N (.br (Var.appR N ℓ) a) W) (.br ℓ a) := by
  refine (Rgn.tr_wh N _ W).trans ?_
  simp only [Rgn.tr, LTm.ssubst, LTm.proj_ssubst]
  exact .app_congr (LEqv.proj_cat_appR N ℓ _ _) (.refl a)

example : Rgn.Eqv (round (bindUnit S)) (bindUnit S) ∧ round (bindUnit S) ≠ bindUnit S :=
  ⟨Rgn.back_tr _, round_unit_ne S⟩

#print axioms SSA.CalculiTranslations.Reindexing.Operations.control_C
#print axioms SSA.Sharing.Verbatim.round_eq
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[papers]: ../papers.md
[index]: ../sequential.md
[acceptance]: ../sequential-acceptance.md
[denot]: ../../../../../Silmaril/SSA/Krishnaswami/Trans/Denot/Thms.lean
[reindex]: ../../../../../Silmaril/SSA/CalculiTranslations/Reindexing/Thms.lean
[weaker]: ../../../../../Silmaril/SSA/CalculiTranslations/Reindexing/Checks.lean
[back]: ../../../../../Silmaril/SSA/Krishnaswami/Lex/Back/Thms.lean
[atoms]: ../../../../../Silmaril/SSA/SSASharing/Verbatim/Checks.lean
[verbatim]: ../../../../../Silmaril/SSA/SSASharing/Verbatim/Thms.lean
[found]: ../comparisons/foundations.md
[trans]: ../comparisons/translations.md
[purity]: ../current.md#eec-duality-and-purity
[puremodel]: ../../../../../Silmaril/SSA/ModelPurity/README.md
[lex]: ../comparisons/lexical.md
[sharing]: ../../ssa-sharing.md
[ord]: ../comparisons/ordinary.md
[nest]: ../../ssa-nesting.md
[closure]: ../../ssa-closure.md
