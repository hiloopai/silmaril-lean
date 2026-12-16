module

public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/PoolWeak.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

theorem proof_sub {R' : St → St' → Prop} (hS : WSim U V R μ) (hsub : ∀ u v, R' u v → R u v)
    (hkeep : ∀ u v u' v', R' u v → U.tr u u' → R u' v' → R' u' v') : WSim U V R' μ where
  step := fun u v u' hR hs => by
    rcases hS.step u v u' (hsub u v hR) hs with ⟨v₁, v', h1, h2, hR'⟩ | ⟨hR', hμ⟩
    · exact Or.inl ⟨v₁, v', h1, h2, hkeep u v u' v' hR (Or.inl hs) hR'⟩
    · exact Or.inr ⟨hkeep u v u' v hR (Or.inl hs) hR', hμ⟩
  move := fun u v b u' hR hm => by
    obtain ⟨b', v', hv', hb, hR'⟩ := hS.move u v b u' (hsub u v hR) hm
    exact ⟨b', v', hv', hb, hkeep u v u' v' hR (Or.inr ⟨b, hm⟩) hR'⟩
  bot := fun u v hR hb => hS.bot u v (hsub u v hR) hb

end WSim

end Sys

end SSA
