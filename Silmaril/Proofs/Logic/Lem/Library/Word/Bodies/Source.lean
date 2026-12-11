module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Integer
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core Elaboration
variable {base} {s : Representation.Shapes (Scalar.types base)} {t}
  (v : Site s t) (ns : Namespace) (b : Recursion.Source.Binding) (a : Ty 0)

theorem site_checked {u : Body v.world.frag ⟨0,a⟩} (h : v.check b a false ns = .ok u) :
    ∃ x rhs, bindingRhs b = some (x,rhs) ∧ Lowers v.world ns [] [] Fin.elim0 rhs.val a u.erase := by
  unfold Site.check at h
  cases he : bindingRhs b with
  | none => simp [he, reject] at h
  | some pair =>
    rcases pair with ⟨x,rhs⟩
    rw [he] at h
    dsimp only at h
    generalize checkBodyWith _ _ _ _ _ _ = r at h
    cases r with
    | error => cases h
    | ok c => cases h; exact ⟨x, rhs, rfl, c.lowers⟩

theorem functional_checked {u : Body v.world.frag ⟨0,a.arr a⟩} (h : functional v ns b a = .ok u) :
    ∃ (x : Surface.Name) (rhs : Surface.Expr) (z : Term v.world.frag (Ctx.push Fin.elim0 a) a),
      bindingRhs b = some (x,rhs) ∧ Lowers v.world ns [] [x.val] (Ctx.push Fin.elim0 a) rhs.val a z.erase ∧ u = .lam z := by
  unfold functional at h
  cases he : bindingRhs b with
  | none => simp [he, reject] at h
  | some pair =>
    rcases pair with ⟨x,rhs⟩
    rw [he] at h
    dsimp only at h
    generalize synthWith _ _ _ _ _ _ _ _ _ = r at h
    cases r with
    | error => cases h
    | ok c =>
      change (requireType _ _ c >>= _) = _ at h
      generalize requireType _ _ c = w at h
      cases w with
      | error => cases h
      | ok k => cases h; exact ⟨x,rhs,k.term,rfl,k.lowers,rfl⟩

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
