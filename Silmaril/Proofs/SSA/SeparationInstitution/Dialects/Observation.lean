module

public import Silmaril.SSA.SeparationInstitution.Dialects.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Nom
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.Typed
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.Dialects

variable {X G : Type} [Nominal Nat X]

/-- Any conflict-free endpoint of any base with any UB policy has an
SC realization, hence is admitted by the selected base and policy. -/
theorem execution_iff (b : Base) (p : Option RacePolicy) (pool : G → State X)
    (i : G) (pre : Set Store) (q : X → Set Store) :
    execution b p i pool pre q ↔ ∀ h ∈ pre, Sound (pool i) h (Native.post q) := by
  constructor
  · intro ht h hh g w aux s es σ' w' s' b' p' split decode log obs ok
    have scPath := (Observations.completed_of_safe (M := scObs s) ok).mp (Base.to_full obs)
    exact ht h hh g w aux s es σ' w' s' split decode log (b.of_sc p scPath) ok
  · intro ht h hh g w aux s es σ' w' s' split decode log obs ok
    exact ht h hh split decode log obs ok

theorem full_observation_eq (b : Base) :
    b.observe (some .conflicts) = Base.sc.observe (some .conflicts) := by
  funext s es z
  cases b with
  | sc => rfl
  | tso => exact propext full_tso_iff
  | ra => exact propext full_ra_iff

private theorem feasible_prefix {s z : World Slot} {es : List (Event Slot)}
    (path : (sc Slot).Path s es z) (xs ys : List (Event Slot)) (eq : es = xs ++ ys) :
    (scObs s).feasible xs := by
  induction path generalizing xs with
  | nil =>
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨_, .nil _⟩
  | silent step _ _ => cases step
  | visible step _ ih =>
    cases xs with
    | nil => exact ⟨_, .nil _⟩
    | cons e xs =>
      obtain ⟨rfl, he⟩ := List.cons.inj eq
      obtain ⟨_, rest⟩ := ih xs he
      exact ⟨_, .visible step rest⟩

/-- A race on a feasible word triggers UB for that word without changing
any reply. Then two different final heaps would both have to decode to
the same scheduled store. No postcondition can make this possible. -/
theorem drf_of_heap (b : Base) (σ : State X) (w : Store)
    (ok : ∀ es σ' w' s', Schedule (fun _ => false) σ w es σ' w' →
      b.observe (some .conflicts) (start w) es s' → w'.val = decode (fun _ => false) s') :
    DRF (fun _ => false) σ w (start w) := by
  rintro es ⟨σ', w', log⟩ ⟨_, path⟩ race
  obtain ⟨pre, e, tail, eq, first⟩ := firstRace_iff.mp race
  have hit : (scObs (start w)).triggers .conflicts es :=
    ⟨pre, e, e, tail, eq, .exact e, feasible_prefix path _ tail (by simpa using eq), first⟩
  have any (z : World Slot) : b.observe (some .conflicts) (start w) es z := by
    rw [full_observation_eq]
    exact .inr hit
  let empty : World Slot := World.initial (fun _ => none)
  let filled : World Slot := World.initial (fun _ => some (some (.num 0)))
  have eqHeap := (ok _ _ _ empty log (any empty)).symm.trans (ok _ _ _ filled log (any filled))
  have impossible : (none : Option Value) = some (.num 0) := congrFun eqHeap 0
  cases impossible

end Silmaril.Proofs.SSA.SeparationInstitution.Dialects
