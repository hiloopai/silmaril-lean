module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolWeak.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Run.Sys.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolWeak

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/PoolWeak.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

/-- **A weak simulation and a dead state**: (X0) of refinement.md 4.1, where some steps are not seen.
A state in `R` with a dead state comes, by steps that are not seen, to a dead state in `R` with it:
the measure goes down at each. -/
theorem dead (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (hd : V.Dead v) :
    ∃ u', U.SReach u u' ∧ R u' v ∧ U.Dead u' :=
  proof_dead hS hR hd

/-- With a measure that is constant every step is seen: a state in `R` with a dead state is dead. -/
theorem dead_zero (hS : WSim U V R fun _ => 0) {u : St} {v : St'} (hR : R u v)
    (hd : V.Dead v) : U.Dead u :=
  proof_dead_zero hS hR hd

end WSim

end Sys

end SSA
