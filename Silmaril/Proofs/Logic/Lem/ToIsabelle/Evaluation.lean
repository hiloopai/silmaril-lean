module

public import Silmaril.Proofs.Logic.Lem.ToIsabelle.Slots

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core

variable {T : Core.TypeModel} {n d : Nat} {F : Fragment} {Γ : Ctx n d} {a b : Ty n} {X : List (Ty n)}

theorem support (t : Term F Γ a) (hg : ∀ i, atoms (Γ i) ⊆ X)
    (ht : termAtoms t.erase ⊆ X) : atoms a ⊆ X := by
  induction t with
  | var i => exact hg i
  | global => exact ht
  | bool => exact List.nil_subset _
  | lam _ ih =>
    obtain ⟨h, hb⟩ := List.append_subset.mp ht
    exact List.append_subset.mpr ⟨h, ih (Fin.cases h hg) hb⟩
  | app _ _ ih _ => exact (List.append_subset.mp (ih hg (List.append_subset.mp ht).1)).2

theorem typed (L : Frame F n) {k : Nat} {Δ : List HOLLight.Ty} (t : Term F Γ a)
    (hg : ∀ i, atoms (Γ i) ⊆ L.types ∧ Δ[i.val]? = some (ty L.types (Γ i)))
    (ht : termAtoms t.erase ⊆ L.types) (hr : L.links k (refs t.erase)) :
    HOLLight.HasType L.sig.sig Δ (term L.types k t.erase) (ty L.types a) := by
  induction t generalizing k Δ with
  | var i => exact .bvar (hg i).2 (ty_wf (hg i).1)
  | global r =>
    obtain ⟨i, hk, eq⟩ := hr 0 (by simp [Term.erase, refs])
    change L.ref i = r at eq
    subst r
    change i.val = k at hk
    subst k
    exact .const (instantiate_nil (ty L.types (L.ref i).type) ▸
      .user (L.lookup i) (L.scheme_wf i) rfl (by simp))
  | bool b => cases b <;> first | exact .truth | exact .falsity
  | lam _ ih =>
    obtain ⟨ha, hb⟩ := List.append_subset.mp ht
    exact .lam (ty_wf ha) (ih (Fin.cases ⟨ha, rfl⟩ hg) hb hr)
  | app _ _ ih ik =>
    exact .app (ih hg (List.append_subset.mp ht).1 (links_left hr))
      (ik hg (List.append_subset.mp ht).2 (links_right hr))

variable (L : Frame F n) (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})
  (ν : HOLLight.FreeEnv (L.model M δ) ρ)

theorem eval {k : Nat} {Δ : List HOLLight.Ty} (t : Term F Γ a)
    (ht : termAtoms t.erase ⊆ L.types) (hr : L.links k (refs t.erase))
    (η : HOLLight.BoundEnv (L.model M δ) ρ Δ) (xs : Env δ Γ)
    (h : L.Related M δ ρ η xs) (ha : atoms a ⊆ L.types) :
    HOLLight.Eval (L.model M δ) ρ ν η (term L.types k t.erase) (ty L.types a)
      (encode T δ ρ ha (t.eval M δ xs)) := by
  induction t generalizing k Δ with
  | var i =>
    obtain ⟨hi, hj, e⟩ := h i
    exact e ▸ HOLLight.Eval.bvar η hj (ty_wf hi)
  | global r =>
    obtain ⟨i, hk, eq⟩ := hr 0 (by simp [Term.erase, refs])
    change L.ref i = r at eq
    subst r
    change i.val = k at hk
    subst k
    exact .const η (eval_slot δ ρ L M i)
  | bool b =>
    cases b
    · have e : HOLLight.Carrier.falsity.{0} = ULift.up false :=
        HOLLight.Carrier.bool_ext (by simp; simp [HOLLight.Carrier.Truth])
      change HOLLight.Eval _ _ _ _ _ .bool (ULift.up false)
      exact e ▸ HOLLight.Eval.falsity
    · have e : HOLLight.Carrier.truth.{0} = ULift.up true :=
        HOLLight.Carrier.bool_ext (by simp; simp [HOLLight.Carrier.Truth])
      change HOLLight.Eval _ _ _ _ _ .bool (ULift.up true)
      exact e ▸ HOLLight.Eval.truth
  | @lam d Γ a b t ih =>
    obtain ⟨h₁, h₂⟩ := List.append_subset.mp ha
    apply HOLLight.Eval.lam (ty_wf h₁)
    intro y
    obtain ⟨x, rfl⟩ := (encode T δ ρ h₁).surjective y
    rw [encode_apply δ ρ ha h₁ h₂]
    apply ih (List.append_subset.mp ht).2 hr _ (xs.push x) _ h₂
    exact Fin.cases ⟨h₁, rfl, rfl⟩ h
  | app t u ih ik =>
    obtain ⟨ht, hu⟩ := List.append_subset.mp ht
    have hf := support t (fun i => (h i).choose) ht
    have hx := (List.append_subset.mp hf).1
    have e := HOLLight.Eval.app (ih ht (links_left hr) η xs h hf) (ik hu (links_right hr) η xs h hx)
    rw [encode_apply δ ρ hf hx ha] at e
    exact e

end Silmaril.Logic.Lem.ToIsabelle.Proofs
