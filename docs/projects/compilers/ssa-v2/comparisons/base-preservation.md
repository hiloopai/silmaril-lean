# Base S2 · Weakening through replacement

Neel Krishnaswami’s *ssa-v2*, `notes/lab-assertions.md` §§4.9, 6.1
and `notes/lab-assertions-theory.md` §1.3, at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md).
The tests below are new Silmaril proofs in the pinned `SSA.Ref.Der`.
They use the standard machine, infinite decidable names and
`HeapTypicality.effects`. Names are in `SSA.BasePreservation` unless indicated.

| Scope of S2 | Evidence and conclusion |
| --- | --- |
| Original `Std.specs`, live ghost observation | [Observation][obs] `sample_total` allocates from the empty heap, observes the cell at the returned address and passes **both** address and contents to the exit. `post_iff` fixes the result and the singleton heap for each witness. `not_heapCode` checks that the earlier syntactic criterion excludes this producer. |
| Original one-name replacement | `replacement_subst` and `replacement_wk` derive the forwarding equation for any argument, substitution and added sort. `last_subst` allows any frame and continuation whose endpoint typings lie in `Standard.WithProducers`. The new inference can end in `replace`. |
| Imprecise allocation, same machine | [Grades][grades] `scheduler_total` and `scheduler_wk` keep **total nonblocking** typings of the original scheduler region and label. [BaseStructure.Weakening][weak] `no_region_det` and `no_label_det` exclude determinism at every mode after adding a location. Its two underivable equations still refute unrestricted syntactic S2 for general valid contracts. |
| Arbitrary contracts, fixed effect table | `Grades.loose_wk` preserves the mode, precondition and stoup while forgetting the region effect if the input derivation excludes `roInv`. This uses `Standard.loose_reg`. |

The fresh-exit premise of replacement mentions the **target** environment.
Substituting a closed typing by itself only bounds freshness against the
old one. Here `opFresh` supplies the new bound. The residual frame of
`observe` carries freshness on the empty heap. Functionality fixes the
observed value, and `post_subst` transports the relation through both
binders. In the imprecise example the read ghost is existential, so
uncertainty about the pointer does not prevent reading and freeing the cell.

**Limit.** This tests a functional observation at an exact address.
Unrestricted weakening with `Std.specs` remains open, including producers
requiring both active read-only invariance and equality-based effect transfer.
In the [earlier ghost test][standard], `ghost_no_last_replace` excludes
reapplying replacement after weakening but `ghost_equation` and
`producer_wk` still derive the equation. Loss of a particular last rule
does not establish underivability.

## Public client

```lean
import Silmaril.SSA.BasePreservation.Observation.Thms
import Silmaril.SSA.BasePreservation.Grades.Thms

open SSA SSA.Ref SSA.BaseStructure SSA.BasePreservation

example : Der (SSA.Std.specs ℕ) (HeapTypicality.effects ℕ)
    (wk Observation.addr (Observation.equation (Γ := []) (.pop (SSA.Std.SPOp.num 3) .unit))) :=
  Observation.replacement_wk _ _

example :
    Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
      (wk Observation.addr (Weakening.regionTyping ℕ .tot Fx.nbOnly)) ∧
    ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ)
      (wk Observation.addr (Weakening.regionTyping ℕ .tot Fx.detNb)) :=
  ⟨(Grades.scheduler_wk ℕ _).1, Weakening.no_region_det ℕ .tot .detNb trivial⟩
```

```sh
for part in Observation Grades; do
  mod=Silmaril.SSA.BasePreservation.$part.Thms
  lake build --wfail +$mod
  lake env leanchecker --fresh $mod
done
```

[obs]: ../../../../../Silmaril/SSA/BasePreservation/Observation/Thms.lean
[grades]: ../../../../../Silmaril/SSA/BasePreservation/Grades/Thms.lean
[weak]: ../../../../../Silmaril/SSA/BaseStructure/Weakening/Thms.lean
[standard]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean
