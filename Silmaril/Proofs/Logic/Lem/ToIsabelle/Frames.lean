module

public import Silmaril.Logic.Lem.ToIsabelle.Model

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core

variable {T : Core.TypeModel} {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n} {X : List (Ty n)}

variable (f : Hom F G) (t : Term F Γ a)

private theorem refs_map : Lem.ToHOL.refs (t.map f) = (Lem.ToHOL.refs t).map (Ref.map f) := by
  induction t <;> simp [Term.map, Lem.ToHOL.refs, *]

private theorem domains_map : Lem.ToHOL.domains (t.map f) = Lem.ToHOL.domains t := by
  induction t <;> simp [Term.map, Lem.ToHOL.domains, *]

private theorem frame_ext {L L' : Frame F n} (hl : L.layout = L'.layout)
    (hb : L.binding.refs = L'.binding.refs) : L = L' := by
  cases L; cases L'; cases hl
  cases Lem.ToHOL.Binding.ext hb; rfl

theorem frame_map : frame (t.map f) = (frame t).map f := by
  refine frame_ext ?_ (refs_map f t)
  simp only [frame, Frame.map, Lem.ToHOL.layout, Lem.ToHOL.makeLayout, domains_map, refs_map,
    List.map_map]
  rfl

theorem term_map (k : Nat) : term X k (t.map f) = term X k t := by
  unfold term
  induction t generalizing k <;> simp [Term.map, Lem.ToHOL.emit, refs_map, *]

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

theorem pull_related (hg : Lem.ToHOL.Fits L.types Γ (ctx L.types Γ))
    (ν : HOLLight.FreeEnv (L.model M δ) ρ)
    {η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)} {xs : Env δ Γ}
    (he : L.Related M δ ρ η xs) : Lem.ToHOL.pull L.binding M δ ρ hg ν η = xs := by
  funext i
  obtain ⟨_, _, e⟩ := he i
  have hi : i.val < (ctx L.types Γ).length := by simp [ctx]
  unfold Lem.ToHOL.pull
  refine (encode T δ ρ (hg.covers i)).symm_apply_eq.mpr ?_
  exact (dite_eq_left hi).trans e

end Silmaril.Logic.Lem.ToIsabelle.Proofs
