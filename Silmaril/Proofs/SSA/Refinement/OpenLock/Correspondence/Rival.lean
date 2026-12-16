module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-! Krishnaswami's rival permits either mark. Its single move cannot recur. -/

public section

namespace SSA.Refinement.OpenLock.Correspondence.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p g g' : Part A W F}

variable {v w : Finset A × Cfg A S W F X × ULift.{u} Bool}

private theorem same_part :
    (contender X ℓ g g').part = (Pool.Env.acq X ℓ g g').part := by
  funext q
  cases q with
  | up b => cases b <;> rfl

private theorem same_step :
    (sys M sem (contender X ℓ g g')).step = (sys M sem (Pool.Env.acq X ℓ g g')).step := by
  exact congrArg (EStep (X := X) M sem) same_part

theorem move_iff (b : Bool) :
    (sys M sem (contender X ℓ g g')).move v b w ↔
      b = false ∧ (sys M sem (Pool.Env.acq X ℓ g g')).move v b w := by
  constructor
  · intro h
    cases h with
    | mk fit offer mv fit' fresh =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := offer
      exact ⟨rfl, EMove.mk fit ⟨rfl, rfl, rfl, rfl, rfl⟩ mv fit' fresh⟩
  · rintro ⟨rfl, h⟩
    cases h with
    | mk fit offer mv fit' fresh =>
      obtain ⟨h, h', rfl, rfl, rfl⟩ := offer
      rw [← same_part] at fit mv fit'
      exact EMove.mk fit ⟨ULift.ext h, ULift.ext h', rfl, rfl, rfl, rfl⟩ mv fit' fresh

theorem tr_eq :
    (sys M sem (contender X ℓ g g')).tr = (sys M sem (Pool.Env.acq X ℓ g g')).tr := by
  funext v w
  apply propext
  constructor
  · rintro (step | ⟨b, h⟩)
    · rw [same_step] at step
      exact .inl step
    · exact .inr ⟨b, ((move_iff b).mp h).2⟩
  · rintro (step | ⟨_, h⟩)
    · rw [← same_step] at step
      exact .inl step
    · exact .inr ⟨false, (move_iff false).mpr ⟨rfl, h⟩⟩

theorem at_iff (P : Test A S W F X) (σ : Cfg A S W F X) (q q' : ULift.{u} Bool) :
    At M sem P (contender X ℓ g g') D σ q q' ↔ At M sem P (Pool.Env.acq X ℓ g g') D σ q q' := by
  unfold At Sys.Reach Disabled
  rw [tr_eq]
  rfl

private theorem endpoints {b} (h : (sys M sem (Pool.Env.acq X ℓ g g')).move v b w) :
    v.2.2.down = false ∧ w.2.2.down = true := by
  cases h with
  | mk _ offer _ _ _ => exact ⟨offer.1, offer.2.1⟩

private theorem stays (h : (sys M sem (Pool.Env.acq X ℓ g g')).Reach v w)
    (used : v.2.2.down = true) : w.2.2.down = true := by
  induction h with
  | refl => exact used
  | tail _ tr ih =>
    rcases tr with hs | ⟨_, hm⟩
    · cases hs; exact ih
    · exact (endpoints hm).2

theorem no_inf :
    ¬ (sys M sem (Pool.Env.acq X ℓ g g')).Inf v ∧ ¬ (sys M sem (contender X ℓ g g')).Inf v := by
  constructor
  · rintro ⟨I, h, next⟩
    obtain ⟨_, _, _, mv, h'⟩ := next _ h
    obtain ⟨_, _, hr, mv', _⟩ := next _ h'
    cases (stays hr (endpoints mv).2).symm.trans (endpoints mv').1
  · rintro ⟨I, h, next⟩
    obtain ⟨_, _, _, mv, _⟩ := next _ h
    cases ((move_iff true).mp mv).1

theorem observations (σ τ : Cfg A S W F X) (q q' : ULift.{u} Bool) :
    let E := contender X ℓ g g'
    let U := Pool.Env.acq X ℓ g g'
    (Ends M sem E D σ q τ q' ↔ Ends M sem U D σ q τ q') ∧
    (Covers M sem E D σ q q' ↔ Covers M sem U D σ q q') ∧
    (DivAt M sem E D σ q q' ↔ DivAt M sem U D σ q q') ∧
    (Infs M sem E D σ q ↔ Infs M sem U D σ q) ∧
    (OpenLock.StuckAt M sem E D σ q q' ↔ Pool.StuckAt M sem U D σ q q') := by
  dsimp only
  obtain ⟨hu, he⟩ := no_inf (M := M) (sem := sem) (ℓ := ℓ) (g := g) (g' := g') (v := (D, σ, q))
  refine ⟨?_, ?_, ?_, iff_of_false he hu, at_iff dead σ q q'⟩
  · unfold Ends Sys.Reach
    rw [tr_eq]
    rfl
  · unfold Covers Sys.Reach
    rw [tr_eq]
    rfl
  · unfold DivAt Sys.Reach Sys.Div
    rw [tr_eq, same_step]
    rfl

end SSA.Refinement.OpenLock.Correspondence.Proofs
