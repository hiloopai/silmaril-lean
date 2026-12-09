module

public import Silmaril.Machine.BPF.Model.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Model

open Silmaril.Machine.BPF.Model

variable {P I B : Type} {a b : Profile P I B}

theorem antisymm (h : a.Refines b) (k : b.Refines a) : a = b := by
  have hs : a.supported = b.supported := funext fun p =>
    propext ⟨fun hp => (k p hp).1, fun hp => (h p hp).1⟩
  have hb : a.allows = b.allows := funext fun p => funext fun i => funext fun r =>
    propext ⟨fun hr => (h p (k p (a.within hr)).1).2 i r hr,
      fun hr => (k p (h p (b.within hr)).1).2 i r hr⟩
  cases a; cases b; cases hs; cases hb; rfl

theorem sup_refines (c : Profile P I B → Prop) (b : Profile P I B) :
    (Profile.sup c).Refines b ↔ ∀ a, c a → a.Refines b := by
  constructor
  · intro h a ha p hp
    obtain ⟨hall, hsub⟩ := h p hp
    exact ⟨hall a ha, fun i r hr => hsub i r ⟨hall, a, ha, hr⟩⟩
  · intro h p hp
    refine ⟨fun a ha => (h a ha p hp).1, ?_⟩
    rintro i r ⟨_, a, ha, hr⟩
    exact (h a ha p hp).2 i r hr

theorem refines_inf (c : Profile P I B → Prop) (a : Profile P I B) :
    a.Refines (Profile.inf c) ↔ ∀ b, c b → a.Refines b := by
  constructor
  · intro h b hb p hp
    obtain ⟨hs, hsub⟩ := h p ⟨b, hb, hp⟩
    exact ⟨hs, fun i r hr => (hsub i r hr).2 b hb hp⟩
  · rintro h p ⟨b, hb, hp⟩
    exact ⟨(h b hb p hp).1, fun i r hr =>
      ⟨⟨b, hb, hp⟩, fun d hd hs => (h d hd p hs).2 i r hr⟩⟩

end Silmaril.Proofs.Machine.BPF.Model
