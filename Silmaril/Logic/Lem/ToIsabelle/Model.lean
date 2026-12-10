module

public import Silmaril.Logic.Lem.ToIsabelle.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Types

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {n d : Nat} {F : Fragment} {X : List (Ty n)} {a : Ty n}

theorem ty_wf (h : atoms a ⊆ X) : (ty X a).WellFormed (List.replicate X.length 0) :=
  Proofs.ty_wf h

/-- Distinct covered types never collide, even when their carriers coincide. -/
theorem ty_inj {b : Ty n} (ha : atoms a ⊆ X) (hb : atoms b ⊆ X)
    (e : ty X a = ty X b) : a = b :=
  Proofs.ty_inj ha hb e

theorem ty_scoped (X : List (Ty n)) (a : Ty n) : (ty X a).Scoped 0 :=
  Proofs.ty_scoped X a

variable (T : Core.TypeModel)

theorem carrier_eq (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : atoms a ⊆ X) :
    Native T δ a = ((ty X a).denote (typeModel T X δ) ρ).val :=
  Proofs.carrier_eq T δ ρ h

/-- A bijection even at function types. Equality of translated values therefore
reflects equality in Lem without any assumption about uniformity of globals. -/
def encode (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : atoms a ⊆ X) :
    Val δ a ≃ ((ty X a).denote (typeModel T X δ) ρ).val :=
  (nativeEquiv T δ a).trans (Equiv.cast (carrier_eq T δ ρ h))

namespace Frame

variable {T} (L : Frame F n)

theorem scheme_wf (i : Fin L.count) : (L.scheme i).WellFormed L.sig.sig.tyOps :=
  ⟨ty_wf (L.covers i), ty_scoped _ _⟩

theorem valid : L.sig.sig.Valid := by
  intro s hs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  exact L.scheme_wf i

theorem lookup (i : Fin L.count) : L.sig.sig.consts[i.val]? = some (L.scheme i) := by
  simp [sig]

variable {i : Nat} {s : HOLLight.Scheme}

def slot (h : L.sig.sig.consts[i]? = some s) : Fin L.count :=
  ⟨i, by simpa [sig] using (List.getElem?_eq_some_iff.mp h).choose⟩

theorem scheme_slot (h : L.sig.sig.consts[i]? = some s) : L.scheme (L.slot h) = s :=
  Option.some.inj ((L.lookup (L.slot h)).symm.trans h)

/-- Install just the primitive values. Each slot uses its own fully specified
Lem instance. No assertion or compound term is evaluated to build this model. -/
def model (M : Model F) (δ : TyEnv n) : HOLLight.Model.{0} L.sig.sig where
  toTypeModel := typeModel T L.types δ
  constant _ _ h args :=
    let j := L.slot h
    cast (congrArg (fun t => (t.body.denote (typeModel T L.types δ)
      (HOLLight.Carrier.assignment args)).val) (L.scheme_slot h))
      (encode T δ (HOLLight.Carrier.assignment args) (L.covers j) ((L.ref j).eval M δ))

variable {Γ : Ctx n d} (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

/-- A target environment interprets each displayed local at its translated type. -/
def Related {Δ : List HOLLight.Ty} (η : HOLLight.BoundEnv (L.model M δ) ρ Δ) (xs : Env δ Γ) : Prop :=
  ∀ j, ∃ (h : atoms (Γ j) ⊆ L.types) (hi : Δ[j.val]? = some (ty L.types (Γ j))),
    η j.val _ hi = encode T δ ρ h (xs j)

end Frame
end Silmaril.Logic.Lem.ToIsabelle
