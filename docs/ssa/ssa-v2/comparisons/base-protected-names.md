# Base S2 · Protecting names in an arbitrary producer typing

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10 and 6.1,
`notes/lab-assertions-theory.md` and `notes/lab-assertions-proof.md` §1.3,
and `lean/SSA/Ref/{Sound,Replace}.lean`. These syntactic proofs are new.

**For the five original contracts, an S2 failure requires ghost code
beyond generation and exhale.** Even a combination of active read-only
invariance, both equality-based effect changes, total loops and
escaping allocations is insufficient. This holds for the base
`Ref.Der`, `Std.specs` with its empty equation table,
`HeapTypicality.effects` and infinite decidable names.

For [visible outputs](base-visible-addresses.md), a partial implementation
provably equal to the producer can supply the stronger exit. The
construction recovers totality and the original grade.

## What weakens

| Claims and hypotheses | [Public API in `SSA.BasePreservation.ProtectedNames`][api] |
| --- | --- |
| An ordinary **total** typing has already been reindexed. The input heap uses only parameter names. | [`nonblocking_exit`][producer] reconstructs a total, nonblocking proof of the **stronger** fresh exit for [`Check true`][defs]. No input or output uniqueness, restriction on the typing rules or initial effect promise. Includes `Standard.HeapCode` and observations with [`Owned`][footprints] footprints. |
| Also allow inhales with [`Known`][footprints] values and heaps. | `total_exit` reconstructs totality for `Check false`, including `Footprints.Bounded`. `typed` recovers nonblocking if the ordinary grade promises it and the two exits are [distinguishable][guard]. Visibility of the witness in the result suffices. |
| A whole derivation, including nested replacement | [`Supported.weaken`, `Supported.substitute`][contexts] preserve all four judgments, the mode and the exact effects. Check either condition at replacements, for every substitution. Earlier footprint certificates can also discharge subderivations. All other rules are unrestricted. |
| Only one substitution of one producer | `target` and `equation` require just the ordinary substituted producer typing. [`edited`][reduction] allows a [typed edit][edits] to pass the test, keeping the original equation. [`ProducerTest.call`][caller] then admits every separately typed caller. |

The source proof uses consequence for freshness on **entry**.
The total premise of replacement instead promises freshness on
**return**. Adding a variable strengthens this promise.
Here the [induction][replay] works on the ordinary typing **in the
larger context**. Its ghost parameters and loop variants may mention
the added names. [Reads][actions] and [ghost operations][ghosts] remember in
the frame what the owned input implies about their witnesses.
Allocation supplies a fresh address and stores the specified value.

At [active invariance][invariance], first forget the restriction on
the exit **heap**. The remaining argument test is pure.
[`readOnly`][readonly] and the [exit guard][guard] recover all three
effect predicates when the exit effects are set to one. Invariance
itself now restores the heap restriction. Hidden witnesses are kept
unchanged. A parallel head has no syntax-directed total rule, so the
code test skips that subtree. The whole-derivation theorem includes
partial parallel inferences. No threaded judgment is involved.

## Exact remaining question

[`residual_iff` and `failure`][reduction] prove that unrestricted
S2 is equivalent to the following implication. The
[inline counterexample](inline-independence.md) satisfies steps 1–2 and refutes step 3.

1. Take a [producer][caller] with an inhabited exact input and unique
   result and heap per witness. On enabled parameters each private
   witness occurs in the result or heap. Exclude code passing either
   test above, even after any `ChangeExits.Edit`.
2. Assume **one typing** [`trial p`][defs]. Add one location fresh for
   the original parameters. Type the unchanged code totally with
   `Fx.nbOnly`. The exit witness need only avoid the **old** parameters.
   Hiding the location gives the original typing. `trial_iff` recovers
   the unrestricted input of the ordinary weakening.
3. Derive `ProducerTest.fresh p` at the same input. Compare the code
   directly with the weakened `RTm.specTm` at unrestricted return.
   There is no caller frame or continuation. Any derivation suffices.

Thus the remaining candidates involve an observation or inhale with
unbounded names, or a confined inhale with indistinguishable heaps
at the two exits. Failure of retyping alone does not refute the
implication. In particular both the [coarse pointer][coarse] and
the [empty-heap location inhale][guard] have comparisons.

## Which general claims fail?

| System | Evidence |
| --- | --- |
| Replace only the contents guarantee of allocation by a weaker valid contract | [`Weakening.open_equation_underivable`, `open_label_equation_underivable`, `no_region_det`, `no_label_det`][negative] refute syntactic S2 in all four forms. `Standard.stored_weakened` proves the same four judgments with the original contract. |
| Keep the five contracts, add an action with an imprecise postcondition | [`BaseInsertion.Signature.Total.inserted_type`, `Total.no_weakened`][extra] exclude even partial label typing at any effect, also with the listed typed heap and havoc equations. The source signature permits extra actions. |
| Semantic base judgments or a changed replacement rule | [`Weakening.valid_wk`][negative] transports semantic validity. [Parameterized replacement][parameters] gives unrestricted syntactic weakening in a sound extension. Eliminating the extra inference is [equivalent to S2][caller]. |

## Public client

```lean
import Silmaril.SSA.BasePreservation.ProtectedNames.Thms

open SSA SSA.Std SSA.Ref SSA.BaseStructure SSA.BasePreservation
open Standard Escape ProtectedNames

-- Reapply replacement even if all three ordinary proofs use active invariance.
example (s : Site ℕ) (A : sig.Ty) (h : HeapCode s.c)
    (c : Supported s.produce) (l : Supported s.left) (r : Supported s.right) :
    Proven (wk A s.equation) :=
  (Supported.replace s (fun _ => .inl (heap h)) c l r).weaken A

-- Ignore a coarse observation of the pointer in a temporary cell.
example : ¬ Check false (Coarse.code ℕ).c ∧ Proven (ProducerTest.fresh (Coarse.code ℕ)) := by
  let p := Coarse.code ℕ
  let σ := Subst.ofRen (Ren.wk (Γ := []) (A := Addr))
  have c := covered_of_noReplace (regular_insert (Coarse.total (N := ℕ)) trivial)
  constructor
  · intro ok
    have d := c.substitute σ
    simp only [Parameters.Code.typing, subst, ctx, csubst] at d
    have t := total_exit σ (Footprints.Owned.of_exact p.exactPre) ok d
    have h := Coarse.visible σ t ((), 0)
    rw [supp_cons (I := model ℕ) (Γ := []) (A := Addr) () 0, Nom.supp_name] at h
    exact Finset.notMem_empty 0 (h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · have d : Proven (trial p) := trial_iff.mpr
      (.subEffectReg (c.weaken Addr) ⟨False.elim, False.elim, fun _ => p.nb⟩)
    exact trial_edited d ChangeExits.observed (.inl trivial)

-- Same closed equation. The contents guarantee of allocation matters.
example :
    let j := wk Addr (Weakening.equation ℕ)
    Proven j ∧ j.Valid ∧ ¬ Der (Weakening.specs ℕ) (HeapTypicality.effects ℕ) j :=
  ⟨(stored_weakened ℕ Addr).1, Weakening.open_equation_valid ℕ,
    Weakening.open_equation_underivable ℕ⟩

#check ProtectedNames.residual_iff (N := ℕ)
```

```sh
mod=Silmaril.SSA.BasePreservation.ProtectedNames.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Thms.lean
[defs]: ../../../../Silmaril/SSA/BasePreservation/ProtectedNames/Defs.lean
[producer]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Producer.lean
[replay]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Replay.lean
[actions]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Actions.lean
[ghosts]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Ghosts.lean
[readonly]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/ReadOnly.lean
[invariance]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Invariance.lean
[contexts]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Contexts.lean
[reduction]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ProtectedNames/Reduction.lean
[footprints]: base-footprints.md
[edits]: base-change-exits.md
[caller]: base-producer-test.md
[guard]: base-exit-guard.md
[coarse]: base-coarse-observe.md
[negative]: ../../guides/ssa-base-structure.md#counterexample-to-general-weakening-13
[extra]: base-extra-action.md
[parameters]: base-parameters.md
