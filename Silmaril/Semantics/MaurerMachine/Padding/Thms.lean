module

public import Silmaril.Semantics.MaurerMachine.Padding.Defs

/-! The fresh-cell construction is a section up to natural isomorphism
in the semantic category of computers. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerMachine.Computer

open CategoryTheory
universe u

variable (C : Computer.{u})

noncomputable def extendIso : C ≅ C.extend.computer := C.padIso (C.defaultEncoding false)

@[simp] theorem extend_reply (a : C.extend.A) (s : C.extend.State) :
    C.extend.reply a s = false :=
  (C.extend.reply_eq_iff a s false).2 (C.extend.step a s).property.2

theorem extend_interpret : C.extend.interpret = 𝟭 C.extend.computer.StateObj :=
  C.extend.computer.stateFunctor_id

variable {C D : Computer.{u}}

/-- Transport a homomorphism along the two padding isomorphisms. -/
noncomputable def extendMap (f : C ⟶ D) : C.extend ⟶ D.extend :=
  let g : Hom C.extend.computer D.extend.computer := C.extendIso.inv ≫ f ≫ D.extendIso.hom
  ⟨g, g.op, fun _ => rfl, fun _ _ => (C.extend_reply _ _).trans (D.extend_reply _ _).symm⟩

/-- Names in the target are unique, so the underlying map determines the lift. -/
theorem extend_hom_ext {f g : C.extend ⟶ D.extend} (h : f.toHom = g.toHom) : f = g :=
  Machine.Hom.ext h (funext fun a =>
    (f.map_op a).symm.trans ((congrArg (fun k => k.op (C.extend.op a)) h).trans (g.map_op a)))

noncomputable def extension : Computer.{u} ⥤ Machine.{u} where
  obj C := C.extend
  map f := extendMap f
  map_id C := extend_hom_ext (by
    change C.extendIso.inv ≫ 𝟙 C ≫ C.extendIso.hom = 𝟙 _
    simp)
  map_comp {C} {D} {E} f g := extend_hom_ext (by
    change C.extendIso.inv ≫ (f ≫ g) ≫ E.extendIso.hom =
      (C.extendIso.inv ≫ f ≫ D.extendIso.hom) ≫ (D.extendIso.inv ≫ g ≫ E.extendIso.hom)
    simp)

/-- Forgetting the padded interface recovers the original transition system
naturally, while the memory still has an additional location. -/
noncomputable def extensionForgetIso : 𝟭 Computer.{u} ≅ extension ⋙ Machine.forget :=
  NatIso.ofComponents (fun C => C.extendIso) (fun {C D} f => by
    change f ≫ D.extendIso.hom = C.extendIso.hom ≫ C.extendIso.inv ≫ f ≫ D.extendIso.hom
    simp)

/-- Conjugation of the underlying morphism back to the original computers. -/
noncomputable def restrictMap (f : C.extend ⟶ D.extend) : C ⟶ D :=
  C.extendIso.hom ≫ Machine.forget.map f ≫ D.extendIso.inv

@[simp] theorem restrict_extend (f : C ⟶ D) : restrictMap (extendMap f) = f := by
  change C.extendIso.hom ≫ (C.extendIso.inv ≫ f ≫ D.extendIso.hom) ≫ D.extendIso.inv = f
  simp

@[simp] theorem extend_restrict (f : C.extend ⟶ D.extend) : extendMap (restrictMap f) = f := by
  let g : C.extend.computer ⟶ D.extend.computer := f.toHom
  apply extend_hom_ext
  change C.extendIso.inv ≫ (C.extendIso.hom ≫ g ≫ D.extendIso.inv) ≫ D.extendIso.hom = g
  simp

instance : extension.{u}.Full where
  map_surjective f := ⟨restrictMap f, extend_restrict f⟩

instance : extension.{u}.Faithful where
  map_injective h := Function.LeftInverse.injective restrict_extend h

end Silmaril.Semantics.MaurerMachine.Computer
