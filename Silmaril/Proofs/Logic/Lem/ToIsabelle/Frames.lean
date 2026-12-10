module

public import Silmaril.Logic.Lem.ToIsabelle.Model

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core

variable {T : Core.TypeModel} {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n} {X : List (Ty n)}

theorem ref_atoms (t : Linked F n d) (r : Ref F n) (hr : r ∈ refs t) :
    atoms r.type ⊆ termAtoms t := by
  induction t with
  | var | bool => simp [refs] at hr
  | global => cases List.mem_singleton.mp hr; exact List.Subset.refl _
  | lam _ _ ih => exact List.Subset.trans (ih hr) (List.subset_append_right ..)
  | app _ _ ih ik =>
    rcases List.mem_append.mp hr with h|h
    · exact List.Subset.trans (ih h) (List.subset_append_left ..)
    · exact List.Subset.trans (ik h) (List.subset_append_right ..)

variable (f : Hom F G) (t : Linked F n d)

theorem atoms_map : termAtoms (t.map f) = termAtoms t := by
  induction t <;> simp [Linked.map, termAtoms, Ref.type, Ref.map, *]

theorem refs_map : refs (t.map f) = (refs t).map (Ref.map f) := by
  induction t <;> simp [Linked.map, refs, *]

theorem term_map (k : Nat) : term X k (t.map f) = term X k t := by
  induction t generalizing k <;> simp [Linked.map, term, refs_map, *]

variable (L : Frame F n) (M : Model F) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

theorem exists_target (hg : ∀ i, atoms (Γ i) ⊆ L.types) (xs : Env δ Γ) :
    ∃ η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ), L.Related M δ ρ η xs := by
  let η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ) := fun i A hi => by
    have h : i < d := by simpa [ctx] using (List.getElem?_eq_some_iff.mp hi).choose
    let j : Fin d := ⟨i, h⟩
    have e : ty L.types (Γ j) = A := by simpa [ctx, h, j] using hi
    exact e ▸ encode T δ ρ (hg j) (xs j)
  exact ⟨η, fun j => ⟨hg j, by simp [ctx], rfl⟩⟩

theorem exists_source (hg : ∀ i, atoms (Γ i) ⊆ L.types)
    (η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)) :
    ∃ xs : Env δ Γ, L.Related M δ ρ η xs := by
  have hj (j : Fin d) : (ctx L.types Γ)[j.val]? = some (ty L.types (Γ j)) := by simp [ctx]
  refine ⟨fun j => (encode T δ ρ (hg j)).symm (η j.val _ (hj j)), fun j => ⟨hg j, hj j, ?_⟩⟩
  exact ((encode T δ ρ (hg j)).apply_symm_apply _).symm

end Silmaril.Logic.Lem.ToIsabelle.Proofs
