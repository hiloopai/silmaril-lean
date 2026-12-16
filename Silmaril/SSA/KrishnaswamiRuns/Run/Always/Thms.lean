module

public import Silmaril.SSA.KrishnaswamiRuns.Run.Always.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Run.Always

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/Always.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

variable {S} {P Q : St → Prop} {s s' : St}

/-- An invariant that gives `P` gives `P` at each state that is reached. -/
theorem always_of_inv {I : St → Prop} (hI : ∀ s s', I s → S.tr s s' → I s')
    (hP : ∀ s, I s → P s) (h : I s) : S.Always P s :=
  proof_always_of_inv hI hP h

variable {St' : Type*} {U : Sys St} {V : Sys St'} {R R' : St → St' → Prop}

/-- A simulation under `R` is one under a relation that implies `R` and that a transition of the
first system keeps. -/
theorem Sim.sub (hS : Sim U V R) (hsub : ∀ u v, R' u v → R u v)
    (hkeep : ∀ u v u' v', R' u v → U.tr u u' → R u' v' → R' u' v') : Sim U V R' :=
  Sim.proof_sub hS hsub hkeep

end Sys

end SSA
