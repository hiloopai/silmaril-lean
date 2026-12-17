module

import Silmaril.SSA.RootedMeet.Thms

/-! Import-only tests of the pointer bound and positive rule for Neel Krishnaswami's base calculus. -/

namespace SSA.RootedMeet.Clients
open Nom BasePreservation.Visibility Ref SSA.Std RecordBasis
open Relation (ReflTransGen)

private abbrev Walk (p : Heap ℕ) (x a : ℕ) :=
  ReflTransGen (fun i j => p.val i = some (.name j)) x a

private theorem reach_iff {p : Heap ℕ} {x a : ℕ} :
    Reachable {x} p a ↔ Walk p x a := by
  change (∃ b ∈ ({x} : Finset ℕ), Walk p b a) ↔ Walk p x a
  simp

variable {N : Type} [DecidableEq N] [Infinite N]

def extraCell (n : ℕ) : Heap ℕ := Heap.union (Heap.single 0 (.name 1)) (Heap.single 2 (.num n))

private theorem prefix_extra : Below 0 (extraCell 0) (extraCell 1) := by
  intro a path v h
  have k : a = 0 ∨ a = 1 := by
    clear h
    rw [reach_iff] at path
    induction path with
    | refl => exact .inl rfl
    | tail _ step ih =>
      rcases ih with rfl | rfl
      · right
        simpa [extraCell, Heap.union_val, Heap.single_val] using step.symm
      · simp [extraCell, Heap.union_val, Heap.single_val] at step
  rcases k with rfl | rfl
  · simpa [extraCell, Heap.union_val, Heap.single_val] using h
  · simp [extraCell, Heap.union_val, Heap.single_val] at h

/-- The unallocated pointer target must stay fixed, while the conflicting key must move. -/
theorem tip :
    ∃ π : FinPerm ℕ, π 1 = 1 ∧ π 2 ≠ 2 ∧ Compatible (π • extraCell 0) (extraCell 1) := by
  obtain ⟨π, fix, h, _⟩ := move_common_prefix prefix_extra (Below.refl 0 (extraCell 0))
  have tip : Walk (extraCell 0) 0 1 := .single (by simp [extraCell, Heap.union_val, Heap.single_val])
  refine ⟨π, fix 1 (reach_iff.mpr tip), ?_, h⟩
  intro bad
  have inv : π⁻¹ 2 = 2 := by simpa only [bad] using FinPerm.inv_apply_self π 2
  have zero : (π • extraCell 0).val 2 = some (.num 0) := by
    rw [Heap.smul_val, inv]
    simp [extraCell, Heap.union_val, Heap.single_val]
  have eq := compatible_iff.mp h 2 (Heap.mem_dom_of_eq_some zero) (by simp [extraCell])
  rw [zero] at eq
  simp [extraCell, Heap.union_val, Heap.single_val] at eq

def cycle : Heap ℕ := Heap.union (Heap.single 0 (.name 1)) (Heap.single 1 (.name 0))

theorem cycle_fixed :
    ∃ π : FinPerm ℕ, π 1 = 1 ∧ π 0 = 0 ∧ Compatible (π • cycle) cycle := by
  have first : Walk cycle 0 1 := .single (by simp [cycle, Heap.union_val, Heap.single_val])
  have back : Walk cycle 0 0 := first.tail (by simp [cycle, Heap.union_val, Heap.single_val])
  obtain ⟨π, fix, h, _⟩ := move_common_prefix (Below.refl 0 cycle) (Below.refl 0 cycle)
  exact ⟨π, fix 1 (reach_iff.mpr first), fix 0 (reach_iff.mpr back), h⟩

/-- k pointer edges followed by a numeral, all in the owned heap. -/
def cells (k n : ℕ) : Heap ℕ where
  dom := Finset.range (k + 1)
  val i := if i < k then some (.name (i + 1)) else if i = k then some (.num n) else none
  hdom i := by
    simp only [Finset.mem_range]
    split_ifs <;> simp_all <;> omega

private theorem cells_val (k n i : ℕ) :
    (cells k n).val i = if i < k then some (.name (i + 1)) else if i = k then some (.num n) else none :=
  rfl

theorem chain (k n : ℕ) : cells k n ∈ (terminal ℕ n).sat ((), 0) ∧ (cells k n).dom.card = k + 1 := by
  have reaches : ∀ i ≤ k, Walk (cells k n) 0 i := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).tail (by simp [cells_val, Nat.lt_of_succ_le hi])
  exact ⟨⟨k, reach_iff.mpr (reaches k (le_refl _)), by simp [cells_val]⟩, Finset.card_range _⟩

variable {l : sig.LTy} {L : LTyR (model N) [] l}
  {t u : RTm (model N) [] l (.lab (.arr (.base .loc)))}

theorem terminal_derivation (d : EqAt L t u (terminal N 0)) (e : EqAt L t u (terminal N 1)) :
    Der (specs N) (HeapTypicality.effects N)
      (.eqLab L t u (.arr (.base .loc : sig.Ty) ((terminal N 0).or (terminal N 1)) .none)) :=
  meet_terminal d e

/-- The equivalence retains the stoup and both endpoints. -/
theorem reduction {P Q : Assn (model N) [.base .loc]} (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (P.or Q) ↔ EqAt L t u (twoStep (basis (P.or Q)) P) :=
  meet_loc_iff d e

/-- Compare distinct labels at an exit accepting both terminal values. -/
theorem projection :
    EqAt (.arr (.base .loc : sig.Ty) ((terminal ℕ 0).or (terminal ℕ 1)) .none)
      (.fst (.pair .stoup .stoup)) .stoup ((terminal ℕ 0).or (terminal ℕ 1)) := by
  let K := LTyR.arr (.base .loc : sig.Ty) ((terminal ℕ 0).or (terminal ℕ 1)) .none
  have side (i : ℕ) (h : (terminal ℕ i).Entails ((terminal ℕ 0).or (terminal ℕ 1))) :
      EqAt K (.fst (.pair .stoup .stoup)) .stoup (terminal ℕ i) := by
    have s : Der (specs ℕ) (HeapTypicality.effects ℕ)
        (.lab .part K .stoup (.arr (.base .loc : sig.Ty) (terminal ℕ i) .none)) :=
      .subLab .stoup (.arr h (Fx.le_none _))
    exact .andBeta1 (.fst (.pair s s)) s
  exact meet_terminal (side 0 fun _ _ h => .inl h) (side 1 fun _ _ h => .inr h)
end SSA.RootedMeet.Clients
