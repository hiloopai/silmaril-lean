module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Run.SysLive.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Run.SysLive

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Machine/Run/SysLive.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V6807f849.Sys

open _root_.SSA.Sys

section

variable {St : Type*} (S : Sys St)

variable {S}

/-- A finite run of `S` is one of `S.live`. -/
theorem Reach.live {s s' : St} (h : S.Reach s s') : (SSA.V6807f849.Sys.live S).Reach s s' :=
  Reach.proof_live h

/-- A finite run of `S.live` is one of `S`. -/
theorem Reach.of_live {s s' : St} (h : (SSA.V6807f849.Sys.live S).Reach s s') : S.Reach s s' :=
  Reach.proof_of_live h

/-- A run with infinitely many marked moves is one of the system in which steps count. -/
theorem Inf.live {s : St} (h : S.Inf s) : (SSA.V6807f849.Sys.live S).Inf s :=
  Inf.proof_live h

/-- A sequence of states, each with a run to the next, in which after every place there is a place
whose run has a step or a marked move, gives a run of `S.live` with infinitely many marked moves from
each of its states. -/
theorem live_inf_of_seq {f : ℕ → St} (hr : ∀ i, S.Reach (f i) (f (i + 1)))
    (hm : ∀ i, ∃ j, i ≤ j ∧ ∃ s₁ s₂, S.Reach (f j) s₁ ∧ (S.step s₁ s₂ ∨ S.move s₁ true s₂) ∧
      S.Reach s₂ (f (j + 1))) :
    ∀ i, (SSA.V6807f849.Sys.live S).Inf (f i) :=
  proof_live_inf_of_seq hr hm

/-- A run of `S.live` with infinitely many marked moves has a sequence of states, with a transition of
`S` from each to the next, in which after every place there is a place at which the transition is a
step or a marked move. -/
theorem live_inf_seq {s : St} (h : (SSA.V6807f849.Sys.live S).Inf s) :
    ∃ f : ℕ → St, f 0 = s ∧ (∀ i, S.tr (f i) (f (i + 1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ (S.step (f j) (f (j + 1)) ∨ S.move (f j) true (f (j + 1))) :=
  proof_live_inf_seq h

end

end SSA.V6807f849.Sys
