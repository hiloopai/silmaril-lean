module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Defs

public section
namespace Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem

open CategoryTheory Silmaril.Calculi.Forth Silmaril.Calculi.Forth.TypedInstitution
open Silmaril.Calculi.Forth.Typed (Shape)

variable {T : Type} (d : OpenSystem T) {i j o : Shape T}

theorem closed (a : Arrow .general d.sig i o) (x : d.ReplyAt i) (y : d.system.Reply)
    (h : (x.val, y) ∈ (d.ambient.map a.hom).rel) :
    Typed.Open.ReplyOK d.typing d.policy o y := by
  rcases x with ⟨s | ⟨e, s⟩, hx⟩
  · obtain ⟨p⟩ := a.typed
    exact Typed.Open.exec_safe d.checked d.preserves (Typed.Open.start p hx)
      ((Institution.relational_ok _ _ _ a.code s y).mp h)
  · have eq := (Institution.relational_error d.system.sig d.system.rules d.system.spec a.code e s y).mp h
    subst y
    exact hx

theorem eval_id (i : Shape T) : d.eval (.skip i) = 𝟙 (d.obj i) := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨x, y⟩
  change (x.val, y.val) ∈ (d.ambient.map (𝟙 (⟨i⟩ : Programs .general d.sig))).rel ↔ x = y
  rw [Functor.map_id]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

theorem eval_seq (a : Arrow .general d.sig i j) (b : Arrow .general d.sig j o) :
    d.eval (a.seq b) = d.eval a ≫ d.eval b := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨x, z⟩
  change (x.val, z.val) ∈ (d.ambient.map (a.hom ≫ b.hom)).rel ↔ _
  rw [Functor.map_comp]
  constructor
  · rintro ⟨y, ha, hb⟩
    exact ⟨⟨y, closed d a x y ha⟩, ha, hb⟩
  · rintro ⟨y, ha, hb⟩
    exact ⟨y.val, ha, hb⟩

theorem naturality (a : Arrow .general d.sig i o) :
    d.eval a ≫ d.embed o = d.embed i ≫ d.ambient.map a.hom := by
  apply RelCat.Hom.ext
  apply Set.ext
  rintro ⟨x, z⟩
  constructor
  · rintro ⟨y, ha, hy⟩
    change y.val = z at hy
    subst z
    exact ⟨x.val, rfl, ha⟩
  · rintro ⟨y, hy, ha⟩
    change x.val = y at hy
    subst y
    exact ⟨⟨z, closed d a x z ha⟩, ha, rfl⟩

end Silmaril.Proofs.Calculi.Forth.TypedInstitution.OpenSystem
