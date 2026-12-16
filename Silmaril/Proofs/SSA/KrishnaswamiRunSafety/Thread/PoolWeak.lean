module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolWeak.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/PoolWeak.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

theorem proof_dead (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (hd : V.Dead v) :
    ∃ u', U.SReach u u' ∧ R u' v ∧ U.Dead u' := by
  have key : ∀ n u, μ u = n → R u v → ∃ u', U.SReach u u' ∧ R u' v ∧ U.Dead u' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hn hR
      by_cases hdead : U.Dead u
      · exact ⟨u, Relation.ReflTransGen.refl, hR, hdead⟩
      · have hc : U.bot u ∨ ∃ u', U.tr u u' := Classical.byContradiction fun hc =>
          hdead ⟨fun hb => hc (Or.inl hb), fun u' ht => hc (Or.inr ⟨u', ht⟩)⟩
        rcases hc with hb | ⟨u', hs | ⟨b, hm⟩⟩
        · obtain ⟨v', hv', hb'⟩ := hS.bot u v hR hb
          rcases Relation.ReflTransGen.cases_head hv' with rfl | ⟨v₁, hv₁, -⟩
          · exact (hd.1 hb').elim
          · exact (hd.2 v₁ (Or.inl hv₁)).elim
        · rcases hS.step u v u' hR hs with ⟨v₁, v', hv₁, -, -⟩ | ⟨hR', hlt⟩
          · exact (hd.2 v₁ (Or.inl hv₁)).elim
          · obtain ⟨u'', hr, hR'', hd''⟩ := ih (μ u') (hn ▸ hlt) u' rfl hR'
            exact ⟨u'', Relation.ReflTransGen.head hs hr, hR'', hd''⟩
        · obtain ⟨b', v', hv', -, -⟩ := hS.move u v b u' hR hm
          exact (hd.2 v' (Or.inr ⟨b', hv'⟩)).elim
  exact key (μ u) u rfl hR

theorem proof_dead_zero (hS : WSim U V R fun _ => 0) {u : St} {v : St'} (hR : R u v)
    (hd : V.Dead v) : U.Dead u := by
  refine ⟨fun hb => ?_, fun u' ht => ?_⟩
  · obtain ⟨v', hv', hb'⟩ := hS.bot u v hR hb
    rcases Relation.ReflTransGen.cases_head hv' with rfl | ⟨v₁, hv₁, -⟩
    · exact hd.1 hb'
    · exact hd.2 v₁ (Or.inl hv₁)
  · rcases ht with hs | ⟨b, hm⟩
    · rcases hS.step u v u' hR hs with ⟨v₁, v', hv₁, -, -⟩ | ⟨-, hlt⟩
      · exact hd.2 v₁ (Or.inl hv₁)
      · exact Nat.lt_irrefl 0 hlt
    · obtain ⟨b', v', hv', -, -⟩ := hS.move u v b u' hR hm
      exact hd.2 v' (Or.inr ⟨b', hv'⟩)

end WSim

end Sys

end SSA
