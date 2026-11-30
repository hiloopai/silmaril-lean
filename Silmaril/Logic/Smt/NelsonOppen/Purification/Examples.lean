module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Thms

@[expose] public section

/-! Purification of a disequality and a negated binary relation with mixed nested terms. -/

namespace Silmaril.Logic.Smt.NelsonOppen.Purification.Examples

open Silmaril.Logic.Institution.Examples

inductive TestSort where
  | input | intermediate
  deriving DecidableEq

inductive LeftOp : (n : Nat) → (Fin n → TestSort) → TestSort → Type where
  | inc : LeftOp 1 (fun _ => .input) .intermediate

inductive RightOp : (n : Nat) → (Fin n → TestSort) → TestSort → Type where
  | double : RightOp 1 (fun _ => .intermediate) .input

inductive RightRel : (n : Nat) → (Fin n → TestSort) → Type where
  | lt : RightRel 2 (fun _ => .input)

def left : Language TestSort := ⟨LeftOp, fun _ _ => Empty⟩

def right : Language TestSort := ⟨RightOp, RightRel⟩

def scope : Fin 1 → TestSort := fun _ => .input

def x : EQ.Term (left.sum right).toFOL.toSignature scope TestSort.input := .var 0

def nested : EQ.Term (left.sum right).toFOL.toSignature scope TestSort.input :=
  .app (.inr RightOp.double) (fun _ => .app (.inl LeftOp.inc) (fun _ => x))

def input : List (Literal (left.sum right) scope) :=
  [⟨false, .eq nested x⟩, ⟨false, .rel (.inr RightRel.lt) (Fin.cons nested fun _ => x)⟩]

def model : FOL.Structure (left.sum right).toFOL where
  carrier _ := Nat
  op op args := match op with
    | .inl .inc => args 0 + 1
    | .inr .double => 2 * args 0
  rel rel args := match rel with
    | .inl r => nomatch r
    | .inr .lt => args 0 < args 1

def assignment : ∀ i, model.carrier (scope i) := fun _ => (3 : Nat)

/-- Each copy of the nested term contributes two new variables and one definition per side. -/
theorem mixed_shape :
    (purify input).size = 5 ∧ (purify input).left.length = 3 ∧
      (purify input).right.length = 3 ∧ ((purify input).extension.old 0).val = 4 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The two side lists hold under an extension of the assignment x = 3. -/
theorem mixed_holds :
    ∃ τ, (purify input).extension.restrict τ = assignment ∧ (purify input).Holds model τ := by
  apply (purify_holds_iff model input assignment).1
  intro f hf
  simp only [input, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · change (8 : Nat) ≠ 3
    decide
  · change ¬ (8 : Nat) < 3
    decide

end Silmaril.Logic.Smt.NelsonOppen.Purification.Examples
