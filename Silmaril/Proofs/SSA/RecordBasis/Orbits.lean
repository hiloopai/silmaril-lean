module

public import Silmaril.SSA.RecordBasis.Witness.Defs
import Mathlib.GroupTheory.GroupAction.Defs

/-! Select an orbit of tuples. Selecting an individual witness
arbitrarily would not in general give a well-formed assertion. -/

public noncomputable section

namespace SSA.RecordBasis.Proofs

open Ref Nom SSA.Std RecordSaturation MulAction

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
    (P : Assn (model N) (A :: Y :: Γ))

private abbrev Point (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A Y : sig.Ty) :=
  (model N).env (A :: Y :: Γ) × Heap N

private def options (δ : (model N).env (A :: Γ)) (w : Heap N) : Set (Set (Point N Γ A Y)) :=
  {c | ∃ y, w ∈ P.sat ((δ.1, y), δ.2) ∧ c = orbit (FinPerm N) (((δ.1, y), δ.2), w)}

private theorem options_eq (π : FinPerm N) (δ : (model N).env (A :: Γ)) (w : Heap N) :
    options P (π • δ) (π • w) = options P δ w := by
  have forward (σ : FinPerm N) (d : (model N).env (A :: Γ)) (v : Heap N) :
      options P d v ⊆ options P (σ • d) (σ • v) := by
    rintro c ⟨y, hp, rfl⟩
    exact ⟨σ • y, P.smul_mem σ _ _ hp, (orbit_smul σ ((((d.1, y), d.2), v) : Point N Γ A Y)).symm⟩
  apply Set.Subset.antisymm _ (forward π δ w)
  simpa only [inv_smul_smul] using forward π⁻¹ (π • δ) (π • w)

-- The choice sees the invariant set of options only.
private def pick (choices : Set (Set (Point N Γ A Y))) : Set (Point N Γ A Y) :=
  Classical.epsilon (· ∈ choices)

private def select : Assn (model N) (A :: Y :: Γ) where
  sat δ := {w | w ∈ P.sat δ ∧ w ∈ (basis (hidden P)).sat (δ.1.1, δ.2) ∧
    pick (options P (δ.1.1, δ.2) w) = orbit (FinPerm N) (δ, w)}
  smul_mem π δ w h := by
    let d : (model N).env (A :: Γ) := (δ.1.1, δ.2)
    refine ⟨P.smul_mem π _ _ h.1, (basis (hidden P)).smul_mem π d w h.2.1, ?_⟩
    change pick (options P (π • d) (π • w)) = orbit (FinPerm N) (π • (δ, w))
    rw [options_eq, orbit_smul]
    exact h.2.2

theorem witness_basis :
    ∃ R, R.Entails P ∧ hidden R = basis (hidden P) ∧ OneOrbit R := by
  refine ⟨select P, fun _ _ z => z.1, ?_, ?_⟩
  · apply Assn.ext
    rintro ⟨γ, x⟩
    ext w
    constructor
    · rintro ⟨_, h⟩
      exact h.2.1
    · intro hw
      obtain ⟨y, hy⟩ := hw.1
      have nonempty : (options P (γ, x) w).Nonempty := ⟨_, y, hy, rfl⟩
      have mem : pick (options P (γ, x) w) ∈ options P (γ, x) w := Classical.epsilon_spec nonempty
      obtain ⟨z, hz, eq⟩ := mem
      exact ⟨z, hz, hw, eq⟩
  · intro γ x w y z hy hz
    let a : Point N Γ A Y := (((γ, y), x), w)
    let b : Point N Γ A Y := (((γ, z), x), w)
    have eq : orbit (FinPerm N) a = orbit (FinPerm N) b := hy.2.2.symm.trans hz.2.2
    have mem : b ∈ orbit (FinPerm N) a := eq.symm ▸ mem_orbit_self b
    obtain ⟨π, h⟩ := mem_orbit_iff.mp mem
    exact ⟨π, congrArg (fun p => p.1.1.1) h, congrArg (fun p => p.1.2) h,
      congrArg Prod.snd h, congrArg (fun p => p.1.1.2) h⟩

end SSA.RecordBasis.Proofs
