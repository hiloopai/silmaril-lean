module

import Silmaril.SSA.KrishnaswamiUnifCounting.Thms
import Silmaril.SSA.StandardLazyBack.Thms
import all tests.ssa.«lazy-back-start».Examples

/-! Independent standard-heap examples for Neel Krishnaswami's marking
parameter. The earlier two-thread entry works with a nonconstant marking.
It also exhibits why entry alone cannot discharge the run hypotheses.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V710257e1.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

def marked (q : E.Q) : Prop := q = (emp : R)
abbrev observer := Env.lazyOf M sem E ∅ Rs marked
abbrev recipient := SSA.SC.Pool.Env.liberal M sem E marked
abbrev fz (_ : Unit) : Val ℕ := .num 7

private theorem eqv (π : FinPerm ℕ) (_ : ∀ a ∈ (∅ : Finset ℕ), π a = a) (q : E.Q)
    (h : marked q) : marked (π • q) := by
  unfold marked at *
  rw [h, NomSepAlg.smul_emp]

private theorem named : E.Named ∅ :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
    fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩

private theorem observerNamed : observer.Named ∅ := by
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have lib : recipient.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul named eqv
  exact Env.Named.lazy Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
    (Std.thrD16 ℕ).sem_smul (fun _ _ _ _ _ _ => trivial) lib
    (fun π hp o h => eqv π hp o.env h) (fun _ _ _ => rfl)

/-- The new marking only calls for a new proof that the observer is named. -/
theorem markedEntry : BackStart M sem E owns ∅ Rs marked D source x := by
  have h := Comparison.entry_at_false.mpr entry.1
  exact { h with known := ⟨observerNamed.mono (Finset.empty_subset _), h.known.pool, h.known.state⟩ }

/-- The model laws, marking, support and outbox separation are all discharged.
The target is related at a nonempty prediction and has the marked base state. -/
theorem markedTarget :
    ∃ o : recipient.Q, LibOk E ∅ o ∧ marked o.env ∧
      LzBackT M sem E marked fz [(1, 2)] ⟨∅⟩ D source x.shown x (D ∪ {2})
        ((bdPerm [(1, 2)] • rest).withTbl source.toTbl) o := by
  have H : BackHyp M sem E fz owns ∅ :=
    StandardLazyBack.backHyp named (fun π _ => (Val.smul_num π 7).symm)
  obtain ⟨o, rel, _, _, ok⟩ := markedEntry.target_ok H eqv rfl
    (Finset.disjoint_empty_right _) separateLists.2.1
  exact ⟨o, ok, rel.env_eq.symm ▸ (show marked x.env.env from rfl), by simpa using rel⟩

/-- Entry starts with an empty source outbox. One genuine pool step from
this very state leaves a result there. -/
theorem outboxAfterReturn :
    source.out = FMap.empty ∧
      ∃ v, (sys M sem observer).step (D, source, Sum.inl x) v ∧ v.2.1.out ≠ FMap.empty := by
  obtain ⟨z, fit⟩ := markedEntry.fit
  have st : Step M sem source x.shown 3 ∅ ∅ ((source.dropThr 3).putOut 3 () emp) :=
    Step.ret (by simp [source, Cfg.one])
  refine ⟨rfl, _, EStep.mk fit st (Finset.disjoint_empty_left _), ?_⟩
  intro e
  have h := congrArg (fun o => o.val 3) e
  simp [Cfg.putOut] at h

/-- At an arbitrary middle state the displayed tokens can disagree. This
state is constructed directly, with no claim that entry reaches it. -/
theorem exceptionalMiddle :
    ∃ g : R, ¬ marked g ∧ ¬ ShownAt M sem E ∅ Rs marked (.inr (x, g)) := by
  let g : R := runTok (Heap ℕ) 3 ⟨.emp, 0⟩
  have ne : g.2 ≠ (emp : R).2 := by
    intro e
    have h := congrArg (fun t => t.2.2.val 3) e
    simp [g, runTok, part_emp] at h
  refine ⟨g, fun h => ne (congrArg Prod.snd h), fun h => ?_⟩
  change g.2 = x.shown.2 at h
  apply ne
  simpa [LzSt.shown, rest, Cfg.one, Tbl.nil, SSA.SC.Pool.markHeld_empty, SSA.SC.Pool.stripTok_empty] using h

end
end SSA.V710257e1.SC.Pool.Examples
