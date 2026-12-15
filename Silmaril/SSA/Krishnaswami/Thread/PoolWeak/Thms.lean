module

public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolWeak

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolWeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

theorem reach (hS : WSim U V R μ) {u u' : St} {v : St'} (hR : R u v) (h : U.Reach u u') :
    ∃ v', V.Reach v v' ∧ R u' v' :=
  proof_reach hS hR h

theorem div (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (h : U.Div u) : V.Div v :=
  proof_div hS hR h

theorem inf (hS : WSim U V R μ) {u : St} {v : St'} (hR : R u v) (h : U.Inf u) : V.Inf v :=
  proof_inf hS hR h

end WSim

end Sys

end SSA
