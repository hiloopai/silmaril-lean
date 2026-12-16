module

public import Silmaril.SSA.KrishnaswamiRuns.Run.Always.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Always.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S} {P Q : St → Prop} {s s' : St}

theorem proof_always_of_inv {I : St → Prop} (hI : ∀ s s', I s → S.tr s s' → I s')
    (hP : ∀ s, I s → P s) (h : I s) : S.Always P s := by
  intro s' hr
  have : I s' := by
    induction hr with
    | refl => exact h
    | tail _ ht ih => exact hI _ _ ih ht
  exact hP s' this

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R R' : St → St' → Prop}

theorem Sim.proof_sub (hS : Sim U V R) (hsub : ∀ u v, R' u v → R u v)
    (hkeep : ∀ u v u' v', R' u v → U.tr u u' → R u' v' → R' u' v') : Sim U V R' where
  step := fun u v u' hR hs => by
    obtain ⟨v', hv', hR'⟩ := hS.step u v u' (hsub u v hR) hs
    exact ⟨v', hv', hkeep u v u' v' hR (Or.inl hs) hR'⟩
  move := fun u v b u' hR hm => by
    obtain ⟨b', v', hv', hb, hR'⟩ := hS.move u v b u' (hsub u v hR) hm
    exact ⟨b', v', hv', hb, hkeep u v u' v' hR (Or.inr ⟨b, hm⟩) hR'⟩
  bot := fun u v hR hb => hS.bot u v (hsub u v hR) hb

end Sys

end SSA
