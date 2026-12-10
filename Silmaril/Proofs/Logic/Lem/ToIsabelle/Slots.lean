module

public import Silmaril.Logic.Lem.ToIsabelle.Model

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core

variable {T : Core.TypeModel} {n : Nat} {F : Fragment} {a b : Ty n} {X : List (Ty n)}
  (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

private theorem cast_apply {A B C D : Type} (h : A = C) (k : B = D)
    (l : (A → B) = (C → D)) (f : A → B) (x : A) :
    cast l f (cast h x) = cast k (f x) := by
  cases h; cases k; rfl

theorem encode_apply (hf : atoms (.arr a b) ⊆ X) (ha : atoms a ⊆ X) (hb : atoms b ⊆ X)
    (f : Val δ (.arr a b)) (x : Val δ a) :
    encode T δ ρ hf f (encode T δ ρ ha x) = encode T δ ρ hb (f x) := by
  have h := cast_apply (carrier_eq T δ ρ ha) (carrier_eq T δ ρ hb) (carrier_eq T δ ρ hf)
    (nativeEquiv T δ (.arr a b) f) (nativeEquiv T δ a x)
  refine h.trans ?_
  change cast _ (nativeEquiv T δ b (f ((nativeEquiv T δ a).symm (nativeEquiv T δ a x)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem instantiate_nil (A : HOLLight.Ty) : A.instantiate [] = A := by
  simp [HOLLight.Ty.instantiate]

variable (L : Frame F n) (M : Model F)

private theorem eval_cast {A B : HOLLight.Ty} {v : HOLLight.Value (L.model M δ) ρ A}
    {w : HOLLight.Value (L.model M δ) ρ B} {c : HOLLight.Const}
    (he : HOLLight.ConstEval (L.model M δ) ρ c A v) (h : A = B) (hv : HEq v w) :
    HOLLight.ConstEval (L.model M δ) ρ c B w := by
  cases h; cases hv; exact he

theorem eval_slot (j : Fin L.count) :
    HOLLight.ConstEval (L.model M δ) ρ (.user j.val []) (ty L.types (L.ref j).type)
      (encode T δ ρ (L.covers j) ((L.ref j).eval M δ)) := by
  have he := HOLLight.ConstEval.user (M := L.model M δ) (ρ := ρ)
    (L.lookup j) (L.scheme_wf j) (args := []) rfl (by simp)
  refine eval_cast δ ρ L M he (instantiate_nil _) ?_
  unfold HOLLight.Model.constantInstance
  refine (cast_heq _ _).trans ?_
  change HEq (encode T δ (HOLLight.Carrier.assignment []) (L.covers j) ((L.ref j).eval M δ))
    (encode T δ ρ (L.covers j) ((L.ref j).eval M δ))
  exact (cast_heq _ _).trans (cast_heq _ _).symm

variable {L} {k : Nat} {rs ts : List (Ref F n)}

theorem links_left (h : L.links k (rs ++ ts)) : L.links k rs := by
  intro j hj
  obtain ⟨i, hi, he⟩ := h j (by simp; omega)
  exact ⟨i, hi, by simpa [List.getElem_append, hj] using he⟩

theorem links_right (h : L.links k (rs ++ ts)) : L.links (k + rs.length) ts := by
  intro j hj
  obtain ⟨i, hi, he⟩ := h (rs.length + j) (by simp [hj])
  exact ⟨i, by omega, by simpa [List.getElem_append] using he⟩

end Silmaril.Logic.Lem.ToIsabelle.Proofs
