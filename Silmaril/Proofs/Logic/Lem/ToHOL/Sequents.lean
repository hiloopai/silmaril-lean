module

public import Silmaril.Logic.Lem.ToHOL.Sequents.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core
open Institution.Metatheory.HOL (room Seq sat_iff_shallow)
open CategoryTheory (Discrete)

variable {F : Fragment} {n d : Nat} {l : Layout n} {Γ : Ctx n d}
  {b : Binding F l} {t : Term F Γ .bool} {u : HOLLight.Tm}
  (e : Represents b 0 t u) (h : Fits l.types Γ [])

theorem sat_iff {tm : TypeModel} (M : Model F) (δ : TyEnv n) :
    (room l.sign).Sat (Discrete.mk (b.model M δ)) (e.sequent h) ↔
    ∀ ξ, t.eval M δ ξ = true := by
  let N := b.model M δ
  let E := Σ ρ, HOLLight.FreeEnv N ρ
  let read (x : E) : HOLLight.Carrier.bool.{0} := (Represents.checked (Δ := []) e h).denote N x.1 x.2 .empty
  refine Targets.validateAt M δ t _ _ read HOLLight.Carrier.Truth ?_
    (fun x => pull b M δ x.1 h x.2 .empty) ?_ ULift.up (fun _ => Iff.rfl) ?_
  · refine (sat_iff_shallow N _).trans ⟨?_, ?_⟩
    · rintro hs ⟨ρ, ν⟩
      exact hs ρ ν (by simp [Represents.sequent, Seq.closed])
    · exact fun hs ρ ν _ => hs ⟨ρ, ν⟩
  · intro ξ
    let ρ : HOLLight.TypeValuation.{0} := fun _ => .unit
    obtain ⟨ν, hν⟩ := ToHOL.pull_onto (b := b) M δ ρ h ξ
    exact ⟨⟨ρ, ν⟩, hν⟩
  · exact fun x => Represents.denote (Δ := []) M δ x.1 e h x.2 .empty

theorem entails_of_entails {ps : Set (Sentence F)} {Δ : Set (Seq l.sign)}
    (linked : ∀ s ∈ Δ, LinkedPremise b ps s) (proof : (room.{0} l.sign).Entails Δ (e.sequent h)) :
    (Core.plain.room F).Entails ps t.close := by
  intro M hp δ
  let _ := M.types
  apply (sat_iff e h M.terms δ).mp
  apply proof
  intro s hs
  obtain ⟨_, _, p, _, ep, hc, hm, rfl⟩ := linked s hs
  exact (sat_iff ep hc M.terms δ).mpr (hp p.close hm δ)

end Silmaril.Logic.Lem.ToHOL.Proofs
