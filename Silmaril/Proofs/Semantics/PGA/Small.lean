module

public import Silmaril.Semantics.PGA.Defs
public import Mathlib.Logic.Small.Basic

namespace Silmaril.Proofs.Semantics.PGA

open Silmaril.Semantics.PGA (BoolEvent)
open Silmaril.Elgot.ITree (Approx Tree Visible)

variable {A B : Type}

private def Packed (A B : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => Part (B ⊕ (A × (Bool → Packed A B n)))

private def pack : (n : Nat) → Approx (BoolEvent A) B n → Packed A B n
  | 0, _ => ()
  | n + 1, root => root.map fun
    | .ret b => .inl b
    | .vis (.action a) next => .inr (a, pack n ∘ next)

private def unpack : (n : Nat) → Packed A B n → Approx (BoolEvent A) B n
  | 0, _ => PUnit.unit
  | n + 1, root => root.map fun
    | .inl b => .ret b
    | .inr (a, next) => .vis (.action a) (unpack n ∘ next)

private theorem unpack_pack (n : Nat) (root : Approx (BoolEvent A) B n) :
    unpack n (pack n root) = root := by
  induction n with
  | zero => cases root; rfl
  | succ n ih =>
    simp only [pack, unpack, Part.map_map]
    apply Part.map_id' _ root
    intro layer
    cases layer with
    | ret _ => rfl
    | vis event next =>
      cases event
      simp [Function.comp_def, ih]

public theorem smallTree (A B : Type) : Small.{0} (Tree (BoolEvent A) B) := by
  apply small_of_injective (f := fun (t : Tree (BoolEvent A) B) (n : Nat) => pack n (t.observe n))
  intro first second same
  apply Tree.ext
  intro n
  simpa only [unpack_pack] using congrArg (unpack n) (congrFun same n)

end Silmaril.Proofs.Semantics.PGA
