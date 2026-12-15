module

public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolWeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

theorem proof_reach (hS : WSim U V R μ) {u u' : St} {v : St'} (hR : R u v) (h : U.Reach u u') :
    ∃ v', V.Reach v v' ∧ R u' v' :=
  reach_of (fun u v u' hR ht => by
    rcases ht with hs | ⟨b, hm⟩
    · rcases hS.step u v u' hR hs with ⟨v₁, v', hv₁, hv', hR'⟩ | ⟨hR', -⟩
      · exact ⟨v', (Reach.step hv₁).trans hv'.reach, hR'⟩
      · exact ⟨v, Reach.refl v, hR'⟩
    · obtain ⟨b', v', hv', -, hR'⟩ := hS.move u v b u' hR hm
      exact ⟨v', Reach.move hv', hR'⟩) hR h

theorem proof_div (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (h : U.Div u) : V.Div v := by
  -- a state in `R` with a state that diverges is at `⊥`, or takes a step
  have key : ∀ n u v, μ u = n → R u v → U.Div u →
      V.bot v ∨ ∃ v₁, V.step v v₁ ∧
        ((∃ v' u', V.SReach v₁ v' ∧ R u' v' ∧ U.Div u') ∨ V.Div v₁) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hn hR hd
      rcases hd.unfold with hb | ⟨u', hs, hd'⟩
      · obtain ⟨v', hv', hb'⟩ := hS.bot u v hR hb
        rcases Relation.ReflTransGen.cases_head hv' with rfl | ⟨v₁, hv₁, hr⟩
        · exact Or.inl hb'
        · exact Or.inr ⟨v₁, hv₁, Or.inr (Div.of_sreach hr (Div.of_bot hb'))⟩
      · rcases hS.step u v u' hR hs with ⟨v₁, v', hv₁, hv', hR'⟩ | ⟨hR', hlt⟩
        · exact Or.inr ⟨v₁, hv₁, Or.inl ⟨v', u', hv', hR', hd'⟩⟩
        · exact ih (μ u') (hn ▸ hlt) u' v rfl hR' hd'
  refine ⟨fun v => (∃ v' u, V.SReach v v' ∧ R u v' ∧ U.Div u) ∨ V.Div v,
    Or.inl ⟨v, u, Relation.ReflTransGen.refl, hR, h⟩, ?_⟩
  rintro v (⟨v', u, hr, hR, hd⟩ | hd)
  · rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨v₁, hv₁, hr'⟩
    · exact key (μ u) u v rfl hR hd
    · exact Or.inr ⟨v₁, hv₁, Or.inl ⟨v', u, hr', hR, hd⟩⟩
  · rcases hd.unfold with hb | ⟨v₁, hv₁, hd'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨v₁, hv₁, Or.inr hd'⟩

theorem proof_inf (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  inf_of (fun _ _ _ hR hr => hS.proof_reach hR hr) (fun u v u' hR hm => by
    obtain ⟨b', v', hv', hb, hR'⟩ := hS.move u v true u' hR hm
    rw [hb rfl] at hv'
    exact ⟨v, v', Reach.refl v, hv', hR'⟩) hR h

end WSim

end Sys

end SSA
