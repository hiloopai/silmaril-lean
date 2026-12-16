module

public import Silmaril.Proofs.SSA.BasePreservation.GhostKeyTransfer.Markers

/-! Execution need not choose the footprint guaranteed by availability.
Agreement on the reservation transfers the property to every other
footprint offered in the same typing premise. -/

public section
namespace SSA.BasePreservation.GhostKeyTransfer.Proofs
open Nom Ref SSA.Std BaseStructure Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {G : Assn (model N) Γ}
  {b : Rule} {j : Site.J N} {X : Site.J N → Prop}

theorem uniform (g : Reservation G) (hs : Step (specs N) (HeapTypicality.effects N) X b j)
    (ok : Uniform G b j) : Keeps G b j := by
  cases j with
  | reg m L r P ε =>
    intro H h γ w u hw offer
    have a := lift g h
    cases offer with
    | observe hp hq k i =>
      obtain ⟨s, t⟩ := (split a k).mp hw.2
      exact (split a i).mpr ⟨ok H h _ _ _ hp hq s, t⟩
    | inhale hb hq i =>
      rcases hb with rfl | rfl
      · exact ok H h _ ⟨_, w, hq, hw, i⟩
      · cases hs with
        | inhaleTotal hv _ =>
          obtain ⟨v, p, ⟨hp, s⟩, _⟩ := avail a hv γ w
          exact (split a i).mpr ⟨ok H h _ _ _ ⟨v, hp⟩ ⟨_, hq⟩ s, hw.2⟩
    | refill hp hq k i =>
      cases hs with
      | refillTotal _ _ hv _ =>
        obtain ⟨s, t⟩ := (split a k).mp hw.2
        obtain ⟨v, p, ⟨hx, z⟩, _⟩ := room (lift a (.next .here)) hv _ _ ⟨hp, s⟩ _ _ (join_comm k)
        exact (split a i).mpr ⟨ok H h _ _ _ ⟨v, hx⟩ ⟨_, hq⟩ z, t⟩
    | fresh hy hq i =>
      cases hs with
      | newInhaleTotal hv _ =>
        obtain ⟨v, p, ⟨hp, s⟩, _⟩ := availNu a hv γ emp _ hy (by simp [NomSepAlg.supp_emp])
        exact (split a i).mpr ⟨ok H h _ _ _ ⟨v, hp⟩ ⟨_, hq⟩ s, hw.2⟩
  | _ => exact trivial

end SSA.BasePreservation.GhostKeyTransfer.Proofs
