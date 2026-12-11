module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Defs

/-! # Read a polymorphic proposition against its ordered occurrences

Only the global references and binder types are supplied. Application,
abstraction, Boolean values and variable indices come from the fields.
The final comparison checks all skipped fields before Core type checking.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
open Core
variable {F : Fragment} {n : Nat}

structure Cursor (F : Fragment) (n : Nat) where
  input : Fields
  refs : List (Ref F n)
  domains : List (Ty n)

def parse (fuel d : Nat) (c : Cursor F n) : Option (Core.Linked F n d × Cursor F n) :=
  match fuel, c with
  | _ + 1, ⟨"true" :: xs, rs, ds⟩ => some (.bool true, ⟨xs, rs, ds⟩)
  | _ + 1, ⟨"false" :: xs, rs, ds⟩ => some (.bool false, ⟨xs, rs, ds⟩)
  | _ + 1, ⟨"bound" :: i :: xs, rs, ds⟩ => do
      let j ← (List.finRange d).find? (fun j => toString j.val == i)
      return (.var j, ⟨xs, rs, ds⟩)
  | _ + 1, ⟨"const" :: _ :: _ :: xs, r :: rs, ds⟩ =>
      some (.global r, ⟨xs.drop (typeFieldsAt r.type).length, rs, ds⟩)
  | k + 1, ⟨"abs" :: xs, rs, a :: ds⟩ => do
      let (u, rest) ← parse k (d + 1) ⟨xs.drop (typeFieldsAt a).length, rs, ds⟩
      return (.lam a u, rest)
  | k + 1, ⟨"app" :: xs, rs, ds⟩ => do
      let (f, rest) ← parse k d ⟨xs, rs, ds⟩
      let (x, rest) ← parse k d rest
      return (.app f x, rest)
  | _, _ => none

abbrev Proposition (F : Fragment) (n : Nat) := Term F (Fin.elim0 : Ctx n 0) .bool

variable (key : Ref F n → Elaboration.Key) (rs : List (Ref F n)) (ds : List (Ty n)) (xs : Fields)

/-- Unchecked syntax. Only `read?` verifies the names, types and header. -/
def raw? : Option (Core.Linked F n 0) := do
  guard (rs.all (fun r => (key r).length == 2) && !xs.contains "unsupported")
  let (e, ⟨[], [], []⟩) ← parse xs.length 0 ⟨xs.drop 3, rs, ds⟩ | none
  return e

def read? : Option (Proposition F n) := do
  let e ← raw? key rs ds xs
  if encode key e = xs then e.check Fin.elim0 .bool else none

theorem read_iff (p : Proposition F n) :
    read? key rs ds xs = some p ↔ raw? key rs ds xs = some p.erase ∧ encode key p.erase = xs := by
  simp [read?, Option.bind_eq_some_iff, Core.Linked.check_eq_some_iff]

def Law.read? (L : Operators F) (p : Closed F n) : Option (Proposition F n) :=
  let t := p.term L
  Quantified.read? key (Lem.ToHOL.refs t) (Lem.ToHOL.domains t) xs

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified
