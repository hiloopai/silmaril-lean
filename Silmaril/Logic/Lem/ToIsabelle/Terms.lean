module

public import Silmaril.Logic.Lem.ToIsabelle.Model
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Frames

@[expose] public section

/-! # Checked object terms and value reflection -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {T : Core.TypeModel} {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n}

theorem fits (t : Term F Γ a) : (frame t).Fits 0 t where
  locals := (Lem.ToHOL.fits t).covers
  body _ h := Lem.ToHOL.makeLayout_covers (List.mem_append_right _ h)
  globals i _ h := by simpa only [frame, Lem.ToHOL.binding, Nat.zero_add] using h

theorem frame_map (f : Hom F G) (t : Term F Γ a) :
    frame (t.map f) = (frame t).map f :=
  Proofs.frame_map f t

theorem term_map (f : Hom F G) (t : Term F Γ a) (X : List (Ty n)) (k : Nat) :
    term X k (t.map f) = term X k t :=
  Proofs.term_map f t k

namespace Frame

variable {L : Frame F n} {k : Nat} {t : Term F Γ a}

theorem Fits.bound (h : L.Fits k t) : Lem.ToHOL.Fits L.types Γ (ctx L.types Γ) :=
  ⟨h.locals, fun i _ => by simp [ctx]⟩

theorem Fits.represents (h : L.Fits k t) :
    Lem.ToHOL.Represents L.binding (ctx L.types Γ).length t (term L.types k t) := by
  rw [ctx, List.length_ofFn]
  exact Lem.ToHOL.represents_emit L.binding _ _ _ t h.body h.globals

theorem Fits.result (h : L.Fits k t) : atoms a ⊆ L.types :=
  h.represents.covers h.locals

theorem Fits.context (h : L.Fits k t) :
    ∀ A ∈ ctx L.types Γ, A.WellFormed L.sig.sig.tyOps := by
  intro A ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ty_wf (h.locals i)

theorem Fits.typed (h : L.Fits k t) :
    HOLLight.HasType L.sig.sig (ctx L.types Γ) (term L.types k t) (ty L.types a) :=
  h.represents.typed h.bound

/-- Compiles at a chosen offset, or use `(fits t).checked` for automatic linkage. -/
def Fits.checked (h : L.Fits k t) :
    HOLLight.Checked L.sig.sig (ctx L.types Γ) (ty L.types a) :=
  h.represents.checked h.bound

variable (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

theorem exists_target (hg : ∀ i, atoms (Γ i) ⊆ L.types) (xs : Env δ Γ) :
    ∃ η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ), L.Related M δ ρ η xs :=
  Proofs.exists_target L M δ ρ hg xs

theorem exists_source (hg : ∀ i, atoms (Γ i) ⊆ L.types)
    (η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)) :
    ∃ xs : Env δ Γ, L.Related M δ ρ η xs :=
  Proofs.exists_source L M δ ρ hg η

variable {M δ ρ} (ν : HOLLight.FreeEnv (L.model M δ) ρ)
  {η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)} {xs : Env δ Γ}

theorem Fits.denote (h : L.Fits k t) (he : L.Related M δ ρ η xs) :
    h.checked.denote (L.model M δ) ρ ν η = encode T δ ρ h.result (t.eval M δ xs) :=
  (h.represents.denote M δ ρ h.bound ν η).trans
    (congrArg (fun ys => encode T δ ρ h.result (t.eval M δ ys))
      (Proofs.pull_related L M δ ρ h.bound ν he))

theorem Fits.eval_iff (h : L.Fits k t) (he : L.Related M δ ρ η xs) (x : Val δ a) :
    HOLLight.Eval (L.model M δ) ρ ν η h.checked.term (ty L.types a) (encode T δ ρ h.result x) ↔
      x = t.eval M δ xs := by
  exact (h.checked.eval_iff _ _ _ _ _).trans
    ((iff_of_eq (congrArg (_ = ·) (h.denote ν he))).trans (encode T δ ρ h.result).apply_eq_iff_eq)

end Frame
end Silmaril.Logic.Lem.ToIsabelle
