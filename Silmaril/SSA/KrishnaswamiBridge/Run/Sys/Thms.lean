module

public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Run.Sys

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Sys.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S}

namespace Sim

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop}

/-- A transition is a transition. -/
theorem tr (hS : Sim U V R) {u u' : St} {v : St'} (hR : R u v) (h : U.tr u u') :
    ∃ v', V.tr v v' ∧ R u' v' :=
  proof_tr hS hR h

/-- **A simulation reflects a dead state**: (X0) of refinement.md 4.1. -/
theorem dead (hS : Sim U V R) {u : St} {v : St'} (hR : R u v) (h : V.Dead v) : U.Dead u :=
  ⟨fun hb => h.1 (hS.bot u v hR hb), fun u' ht => by
    obtain ⟨v', hv', -⟩ := hS.tr hR ht
    exact h.2 v' hv'⟩

end Sim

end Sys

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W} {F : St → Prop}

/-- **A dead state, with the steps of the second kind as steps or as moves**: the transitions are
the same, and the states at `⊥` differ by the threads of the second kind. -/
theorem dead_apart_iff {s : St} : W.joined.Dead s ↔ (W.apart F).Dead s ∧ ¬ W.bot₂ s :=
  proof_dead_apart_iff

end Sys3

end SSA
