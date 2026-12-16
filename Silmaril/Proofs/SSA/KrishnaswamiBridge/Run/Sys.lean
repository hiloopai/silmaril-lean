module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Sys.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S}

namespace Sim

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

theorem proof_tr (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.tr u u') :
    ∃ v', V.tr v v' ∧ R u' v' := by
  rcases h with hs | ⟨b, hm⟩
  · obtain ⟨v', hv', hR'⟩ := hS.step u v u' hR hs
    exact ⟨v', Or.inl hv', hR'⟩
  · obtain ⟨b', v', hv', -, hR'⟩ := hS.move u v b u' hR hm
    exact ⟨v', Or.inr ⟨b', hv'⟩, hR'⟩

end Sim

end Sys

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W} {F : St → Prop}

theorem proof_dead_apart_iff {s : St} : W.joined.Dead s ↔ (W.apart F).Dead s ∧ ¬ W.bot₂ s := by
  constructor
  · rintro ⟨hb, ht⟩
    exact ⟨⟨fun h => hb (Or.inl h), fun s' h => ht s' (apart_tr_iff.1 h)⟩, fun h => hb (Or.inr h)⟩
  · rintro ⟨⟨hb, ht⟩, hb₂⟩
    exact ⟨fun h => h.elim hb hb₂, fun s' h => ht s' (apart_tr_iff.2 h)⟩

end Sys3

end SSA
