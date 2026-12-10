module

public import Silmaril.Logic.Lem.ToIsabelle.Model
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Evaluation
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Frames

@[expose] public section

/-! # Checked object terms and value reflection -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core

variable {T : Core.TypeModel} {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n}

theorem ref_atoms (t : Linked F n d) (r : Ref F n) (hr : r ∈ refs t) :
    atoms r.type ⊆ termAtoms t :=
  Proofs.ref_atoms t r hr

/-- Automatically allocate the signature for a single expression. -/
def frame (t : Term F Γ a) : Frame F n where
  types := contextAtoms Γ ++ termAtoms t.erase
  count := (refs t.erase).length
  ref := (refs t.erase).get
  covers i := List.Subset.trans (ref_atoms _ _ (List.get_mem _ i))
    (List.subset_append_right ..)

theorem fits (t : Term F Γ a) : (frame t).Fits 0 t where
  locals i _ h :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨Γ i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩)
  body := List.subset_append_right ..
  globals j hj := ⟨⟨j, hj⟩, (Nat.zero_add _).symm, rfl⟩

private theorem fin_heq {k l : Nat} (e : k = l) {i : Fin k} {j : Fin l} (h : HEq i j) :
    i.val = j.val := by cases e; cases h; rfl

theorem frame_map (f : Hom F G) (t : Term F Γ a) :
    frame (t.map f) = (frame t).map f := by
  simp [frame, Frame.map, Term.erase_map, Proofs.atoms_map, Proofs.refs_map]
  rw [Term.erase_map, Proofs.refs_map]
  exact Function.hfunext (by simp) (by intro i j h; simp [fin_heq (by simp) h])

theorem term_map (f : Hom F G) (t : Term F Γ a) (X : List (Ty n)) (k : Nat) :
    term X k (t.map f).erase = term X k t.erase := by
  rw [Term.erase_map, Proofs.term_map]

namespace Frame

variable {L : Frame F n} {k : Nat} {t : Term F Γ a}

theorem Fits.result (h : L.Fits k t) : atoms a ⊆ L.types :=
  Proofs.support t h.locals h.body

theorem Fits.context (h : L.Fits k t) :
    ∀ A ∈ ctx L.types Γ, A.WellFormed L.sig.sig.tyOps := by
  intro A ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ty_wf (h.locals i)

theorem Fits.typed (h : L.Fits k t) :
    HOLLight.HasType L.sig.sig (ctx L.types Γ) (term L.types k t.erase) (ty L.types a) :=
  Proofs.typed L t (fun i => ⟨h.locals i, by simp [ctx]⟩) h.body h.globals

/-- Compiles at a chosen offset, or use `(fits t).checked` for automatic linkage. -/
def Fits.checked (h : L.Fits k t) :
    HOLLight.Checked L.sig.sig (ctx L.types Γ) (ty L.types a) :=
  ⟨term L.types k t.erase, h.typed⟩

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
  (h.checked.eval_denote _ _ _ _).unique
    (Proofs.eval L M δ ρ ν t h.body h.globals η xs he h.result)

theorem Fits.eval_iff (h : L.Fits k t) (he : L.Related M δ ρ η xs) (x : Val δ a) :
    HOLLight.Eval (L.model M δ) ρ ν η h.checked.term (ty L.types a) (encode T δ ρ h.result x) ↔
      x = t.eval M δ xs := by
  have hv := Proofs.eval L M δ ρ ν t h.body h.globals η xs he h.result
  exact ⟨fun e => (encode T δ ρ h.result).injective (e.unique hv), fun e => e.symm ▸ hv⟩

end Frame
end Silmaril.Logic.Lem.ToIsabelle
