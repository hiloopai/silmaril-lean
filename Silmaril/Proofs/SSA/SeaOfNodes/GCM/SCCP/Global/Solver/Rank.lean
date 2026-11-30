module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Defs
import Silmaril.Semantics.Dataflow.Flat.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Proofs

open Silmaril.MLIR.Arith (Width)
open Silmaril.Semantics.Dataflow (Flat)
open Values (Facts)

variable {Label : List Width → Type} {Input : List Width} {blocks : List (Target Label)}

private theorem coordinate_eq {A : Type*} [PartialOrder A] {r : A → Nat} (strict : StrictMono r)
    {a b : A} (le : a ≤ b) (eq : r a = r b) : a = b := by
  by_contra ne
  exact (Nat.ne_of_lt (strict (lt_of_le_of_ne le ne))) eq

private theorem boolRank_strict : StrictMono Bool.toNat := by decide

private theorem boolRank_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem factsRank_order {Γ : List Width} {a b : Facts Γ} (le : a ≤ b) :
    factsRank a ≤ factsRank b ∧ (factsRank a = factsRank b → a = b) := by
  induction Γ with
  | nil =>
    exact ⟨Nat.le_refl _, fun _ => funext fun _ => funext fun name => nomatch name⟩
  | cons w Γ ih =>
    have head := Flat.rank_strict.monotone (le w .here)
    have tail := ih (a := fun v name => a v (.there name)) (b := fun v name => b v (.there name))
      (fun v name => le v (.there name))
    refine ⟨Nat.add_le_add head tail.1, ?_⟩
    simp only [factsRank]
    intro eq
    have headEq := coordinate_eq Flat.rank_strict (le w .here) (by omega)
    have tailEq := tail.2 (by omega)
    funext v name
    cases name with
    | here => exact headEq
    | there name => exact congrFun (congrFun tailEq _) name

private theorem factsRank_le {Γ : List Width} (facts : Facts Γ) : factsRank facts ≤ 2 * Γ.length := by
  induction Γ with
  | nil => exact Nat.le_refl _
  | cons w Γ ih =>
    have head := (Flat.height _).rank_le (facts w .here)
    have tail := ih (fun v name => facts v (.there name))
    change Flat.rank (facts w .here) ≤ 2 at head
    simp only [factsRank, List.length_cons]
    omega

/-- A sum of pointwise nondecreasing natural ranks can stay equal only
when every coordinate on the list stays equal. -/
private theorem sumMap_order {A : Type*} {xs : List A} {f g : A → Nat}
    (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum ∧
      ((xs.map f).sum = (xs.map g).sum → ∀ x ∈ xs, f x = g x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := le x (by simp)
    have tail := ih (fun y hy => le y (by simp [hy]))
    refine ⟨Nat.add_le_add head tail.1, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    intro eq y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · exact tail.2 (by omega) y mem

theorem rank_le_budget (a : State Label Input) : rank blocks a ≤ budget blocks Input := by
  have marks := (sumMap_order (xs := NaturalLoop.vertices blocks) (g := fun _ => 1)
    (fun src _ => boolRank_le (a.marked src))).1
  have slots := (sumMap_order (xs := sourceSlots blocks)
    (f := fun (src, slot) => (a.recorded src slot).toNat) (g := fun _ => 1)
    (fun (src, slot) _ => boolRank_le (a.recorded src slot))).1
  have args := (sumMap_order (xs := blocks) (g := fun target => 2 * target.1.length)
    (fun target _ => factsRank_le (a.arguments target))).1
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one] at marks slots
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add marks slots) (factsRank_le a.entryFacts)) args

theorem state_eq {a b : State Label Input} (marked : a.marked = b.marked)
    (recorded : a.recorded = b.recorded) (entry : a.entryFacts = b.entryFacts)
    (arguments : a.arguments = b.arguments) : a = b := by
  cases a
  cases b
  cases marked
  cases recorded
  cases entry
  cases arguments
  rfl

theorem rank_strict {a b : State Label Input} (ha : Supported blocks a) (hb : Supported blocks b)
    (le : a ≤ b) (ne : a ≠ b) : rank blocks a < rank blocks b := by
  have marks := sumMap_order (xs := NaturalLoop.vertices blocks)
    (fun src _ => boolRank_strict.monotone (le.1 src))
  have slots := sumMap_order (xs := sourceSlots blocks)
    (f := fun (src, slot) => (a.recorded src slot).toNat)
    (g := fun (src, slot) => (b.recorded src slot).toNat)
    (fun (src, slot) _ => boolRank_strict.monotone (le.2.1 src slot))
  have entry := factsRank_order le.2.2.1
  have args := sumMap_order (xs := blocks) (fun target _ => (factsRank_order (le.2.2.2 target)).1)
  apply lt_of_le_of_ne (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add marks.1 slots.1) entry.1) args.1)
  intro eq
  apply ne
  apply state_eq
  · funext src
    by_cases listed : src ∈ NaturalLoop.vertices blocks
    · exact coordinate_eq boolRank_strict (le.1 src) (marks.2 (by omega) src listed)
    · cases src with
      | none => exact False.elim (listed (by simp [NaturalLoop.vertices]))
      | some target =>
        have absent : target ∉ blocks := fun h => listed (by simp [NaturalLoop.vertices, h])
        rw [ha.marked target absent, hb.marked target absent]
  · funext src slot
    by_cases listed : src ∈ NaturalLoop.vertices blocks
    · have member : (src, slot) ∈ sourceSlots blocks := List.mem_flatMap.mpr
        ⟨src, listed, List.mem_map.mpr ⟨slot, by cases slot <;> decide, rfl⟩⟩
      exact coordinate_eq boolRank_strict (le.2.1 src slot) (slots.2 (by omega) (src, slot) member)
    · rw [ha.recorded src listed slot, hb.recorded src listed slot]
  · exact entry.2 (by omega)
  · funext target
    by_cases listed : target ∈ blocks
    · exact (factsRank_order (le.2.2.2 target)).2 (args.2 (by omega) target listed)
    · rw [ha.arguments target listed, hb.arguments target listed]

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Proofs
