module

public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms

public section

namespace SSA.Refinement.ClosedOverPlus.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

private theorem image_withDeadlock {α β : Type} (f : α → β) (O : Set α) (b : Prop) :
    Option.map f '' withDeadlock O b = withDeadlock (f '' O) b := by
  ext o
  constructor
  · rintro ⟨_, (⟨r, hr, rfl⟩ | ⟨hb, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    · exact Or.inr ⟨hb, rfl⟩
  · rintro (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | ⟨hb, rfl⟩)
    · exact ⟨some r, Or.inl ⟨r, hr, rfl⟩, rfl⟩
    · exact ⟨none, Or.inr ⟨hb, rfl⟩, rfl⟩

variable (R : Over M Mem) {c : St A S X × Views A} {m : Mem}

theorem erase_of_not_faults (hf : ¬ RPoolFaults R.MR c m) :
    erased R c m = M.withSched.outPlus (run c.1) (R.erase m) := by
  have hb : RPoolDeadlocks9BA R.MR c m ↔ M.withSched.Blocked (run c.1) (R.erase m) :=
    rpoolDeadlocks_iff_blocked R hf
  unfold erased outRPlus Machine.outPlus
  rw [← outR_erase_of_not_faults R hf, ← hb]
  cases outR R.MR c m with
  | none => rfl
  | some O => exact congrArg some (image_withDeadlock (Option.map R.eraseRun) O _)

theorem erase_iff :
    erased R c m = M.withSched.outPlus (run c.1) (R.erase m) ↔
      (RPoolFaults R.MR c m → M.withSched.Faults (run c.1) (R.erase m)) := by
  by_cases hf : RPoolFaults R.MR c m
  · rw [erased, outRPlus, outR_eq_none_iff.mpr hf, Machine.outPlus, Machine.out]
    by_cases hs : M.withSched.Faults (run c.1) (R.erase m) <;> simp [hf, hs]
  · exact ⟨fun _ h => (hf h).elim, fun _ => erase_of_not_faults R hf⟩

end SSA.Refinement.ClosedOverPlus.Proofs
