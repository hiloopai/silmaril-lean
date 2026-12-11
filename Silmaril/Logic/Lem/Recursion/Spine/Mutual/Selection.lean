module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Mutual.Selection

/-! # First matching source clauses and dependence on the predecessor list -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual
open Core Elaboration
open Recursion.Clauses.Written (Meanings Assumptions)
variable {w : World} {s : Scope} {t : Surface.Target} {bs : List Source.Binding}
  {i : Fin (names bs).length} {col : Nat} {ps : List String} {a : Ty ps.length}

theorem Pair.first_eq {α : Type} (p : Pair s bs i ps a col) (xs : List α) :
    first bs ((names bs).get i) col xs = some (if xs.isEmpty then p.z else p.c) :=
  Proofs.first_eq p xs

namespace Origin
variable (o : Origin w s t bs) {T : TypeModel} {M : Model w.frag} {m : Meanings o.lex s o.ps T}
  (h : Assumptions o.lex s o.ps M m) {δ : TyEnv o.ps.length} (f g : Env δ (HigherOrder.Mutual.ctx o.S))
include h

theorem base_eq (j) : o.row M m δ f j [] = o.row M m δ g j [] :=
  (o.row_eq h δ f j []).trans (o.row_eq h δ g j []).symm

theorem step_eq (x : Val δ o.elt) (xs : List (Val δ o.elt))
    (same : ∀ j, (o.pos j).At xs (f j) (g j)) (j) :
    o.row M m δ f j (x :: xs) = o.row M m δ g j (x :: xs) := by
  rw [o.row_eq h, o.row_eq h]
  exact o.code.smaller_eq o.smaller x xs same j

end Origin
end Silmaril.Logic.Lem.Recursion.Spine.Mutual
