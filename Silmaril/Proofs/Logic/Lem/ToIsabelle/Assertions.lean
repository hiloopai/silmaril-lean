module

public import Silmaril.Logic.Lem.ToIsabelle.Terms

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core Isabelle
open Isabelle.HOL.Shallow

variable {T : Core.TypeModel} {n d : Nat} {F : Fragment} {Γ : Ctx n d} {L : Frame F n}
  (M : Model F) (δ : TyEnv n)

theorem valid_close (hg : ∀ i, atoms (Γ i) ⊆ L.types) {p : Pure.Formula}
    {wf : (close (ctx L.types Γ) p).WellFormed L.sig []} {P : Env δ Γ → Prop}
    (h : ∀ ρ ν π (η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)) xs,
      L.Related M δ ρ η xs →
        (Pure.Holds (Isabelle.HOL.expand (L.model M δ)) ρ ν π η p ↔ P xs)) :
    Pure.Valid (Isabelle.HOL.expand (L.model M δ)) ⟨close (ctx L.types Γ) p, wf⟩ ↔
      ∀ xs, P xs := by
  constructor
  · intro hv xs
    let ρ := HOLLight.Carrier.assignment.{0} []
    let ν : HOLLight.FreeEnv (L.model M δ) ρ :=
      fun _ A => Classical.choice (HOLLight.Value _ _ A).property
    obtain ⟨η, he⟩ := Frame.exists_target M δ ρ hg xs
    exact (h ρ ν (fun _ => False) η xs he).mp ((holds_close _ _ _ _ _).mp (hv ρ ν _) η)
  · intro hv ρ ν π
    apply (holds_close _ _ _ _ _).mpr
    intro η
    obtain ⟨xs, he⟩ := Frame.exists_source M δ ρ hg η
    exact (h ρ ν π η xs he).mpr (hv xs)

end Silmaril.Logic.Lem.ToIsabelle.Proofs
