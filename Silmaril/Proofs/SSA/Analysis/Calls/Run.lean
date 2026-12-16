module

public import Silmaril.SSA.Analysis.Calls.Defs

/-! Prefix extension for SimpleProfiles on Neel Krishnaswami's typed SSA. -/

public section

namespace Silmaril.Proofs.SSA.Analysis.Calls

open Silmaril.SSA.SimpleProfiles Silmaril.SSA.CallsABI
open Silmaril.SSA.Analysis Silmaril.SSA.Analysis.Calls

variable {env : Env} {α W E : Type} {m : Model W E}
variable {root : Tree (wrappers env) α} {pre : W → Prop}

theorem extends_run {p : Tree (wrappers env) α} {w w' : W} {log tr : List E} {a : α}
    (r : Reachable (flow m root pre) p (log, w)) (run : p.runCalls m w tr a w') :
    Reachable (flow m root pre) (.done a) (log ++ tr, w') := by
  induction p generalizing w log tr with
  | done v =>
    obtain ⟨rfl, rfl, rfl⟩ := run
    simpa using r
  | ask site args next ih =>
    obtain ⟨first, mid, reply, last, call, rest, rfl⟩ := run
    have reached : Reachable (flow m root pre) (next reply) (log ++ first, mid) :=
      Reachable.next (F := flow m root pre) ⟨site, args, next, reply⟩ r ⟨first, call, rfl⟩
    rw [← List.append_assoc]
    exact ih reply reached rest

end Silmaril.Proofs.SSA.Analysis.Calls
