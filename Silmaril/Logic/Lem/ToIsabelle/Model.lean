module

public import Silmaril.Logic.Lem.ToIsabelle.Defs

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {n d : Nat} {F : Fragment} {X : List (Ty n)} {a : Ty n}

theorem ty_wf (h : atoms a ⊆ X) : (ty X a).WellFormed (Lem.ToHOL.ops X) :=
  Lem.ToHOL.wellFormed h

/-- Distinct covered types never collide, even when their carriers coincide. -/
theorem ty_inj {b : Ty n} (ha : atoms a ⊆ X) (hb : atoms b ⊆ X)
    (e : ty X a = ty X b) : a = b :=
  Lem.ToHOL.ty_inj ha hb e

theorem ty_scoped (X : List (Ty n)) (a : Ty n) : (ty X a).Scoped 0 :=
  Lem.ToHOL.scoped_zero X a

variable (T : Core.TypeModel)

abbrev encode := @Lem.ToHOL.encode

/-- Table values convert to shared HOL values even when the carriers
differ, e.g. a small natural versus a lifted individual. -/
theorem encode_native (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : atoms a ⊆ X)
    (x : Val δ a) :
    HEq (encode T δ ρ h x) (representation T δ a (nativeEquiv T δ a x)) := by
  simp only [representation, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Lem.ToHOL.encode_heq T δ ρ h x

namespace Frame

variable {T} (L : Frame F n)

theorem scheme_wf (i : Fin L.count) : (L.scheme i).WellFormed L.sig.sig.tyOps :=
  ⟨ty_wf (L.covers i), ty_scoped _ _⟩

theorem valid : L.sig.sig.Valid := L.layout.valid

theorem lookup (i : Fin L.count) : L.sig.sig.consts[i.val]? = some (L.scheme i) :=
  L.binding.lookup (List.getElem?_eq_getElem i.isLt)

variable {i : Nat} {s : HOLLight.Scheme}

def slot (h : L.sig.sig.consts[i]? = some s) : Fin L.count :=
  ⟨i, L.binding.bound h⟩

theorem scheme_slot (h : L.sig.sig.consts[i]? = some s) : L.scheme (L.slot h) = s :=
  Option.some.inj ((L.lookup (L.slot h)).symm.trans h)

/-- Each slot gets just its resolved primitive at the specified pointed arguments. -/
abbrev model (M : Model F) (δ : TyEnv n) : HOLLight.Model.{0} L.sig.sig :=
  L.binding.model M δ

variable {Γ : Ctx n d} (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

/-- A target environment interprets each displayed local at its translated type. -/
def Related {Δ : List HOLLight.Ty} (η : HOLLight.BoundEnv (L.model M δ) ρ Δ) (xs : Env δ Γ) : Prop :=
  ∀ j, ∃ (h : atoms (Γ j) ⊆ L.types) (hi : Δ[j.val]? = some (ty L.types (Γ j))),
    η j.val _ hi = encode T δ ρ h (xs j)

end Frame
end Silmaril.Logic.Lem.ToIsabelle
