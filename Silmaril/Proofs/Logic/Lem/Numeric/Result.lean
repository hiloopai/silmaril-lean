module
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape.Proofs
variable {w : World} {ns : Namespace} {ls : List String}

private theorem unprefixed (i : FamilyInputs) (h : i.hidden = []) : i = ⟨i.lower, []⟩ := by
  obtain ⟨p, ds⟩ := i
  change ds = [] at h
  subst ds
  rfl

theorem sameInputs {p : Surface.Path} (x y : VisibleFamily w ns ls p) : x.inputs = y.inputs := by
  have name := x.resolves.unique y.resolves
  have sym : x.family = y.family :=
    Option.some.inj (x.found.symm.trans ((congrArg w.familyAt name).trans y.found))
  have profile : x.inputs.lower = y.inputs.lower := x.profile.trans ((congrArg Numeric.Family.profile sym).trans y.profile.symm)
  rcases x.declared with hx | ⟨hx, ex⟩ <;> rcases y.declared with hy | ⟨hy, ey⟩
  · exact (List.cons.inj (hx.symm.trans (name ▸ hy))).1
  · simp [name, hy] at hx
  · simp [name, hy] at hx
  · exact (unprefixed _ ex).trans ((congrArg (fun s => FamilyInputs.mk s []) profile).trans (unprefixed _ ey).symm)

private theorem residual {n} (ds : List (Core.Ty n)) {a b : Core.Ty n}
    (h : ds.foldr Core.Ty.arr a = ds.foldr Core.Ty.arr b) : a = b := by
  induction ds with
  | nil => exact h
  | cons _ _ ih => exact ih (Core.Ty.arr.inj h).2

theorem sameResult {n e ds} {b : Core.Ty n} (u : FamilyFit w ns ls e ds b) {τ key}
    (h : (u.view.inputs.plain.scheme.body.erase u.sizes).subst τ = ds.foldr Core.Ty.arr key) :
    key = u.fit.result.val := by
  have same := u.fit.determined τ key ⟨h, by simp⟩
  rw [same] at h
  exact residual ds (h.symm.trans u.fit.fits.1)

end Silmaril.Logic.Lem.Elaboration.Shape.Proofs
