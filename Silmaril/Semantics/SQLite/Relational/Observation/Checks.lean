module

import Silmaril.Semantics.SQLite.Relational.Observation.Thms
import Silmaril.Semantics.SQLite.Relational.Fragment.Thms

/-! Consumer checks using the point-read executor's existing policy boundaries. -/

namespace Silmaril.SQLite.Relational

variable {p : Profile} (db : Connection p) (call : Invocation p.Ref)

example : CompleteLattice (Ext (Connection p) (Invocation p.Ref) (Outcome p)) := inferInstance

-- An absent observation is deterministic but supplies no outcome.
example : let empty : Ext (Connection p) (Invocation p.Ref) (Outcome p) := ⊥
    empty.AtMostOne db call ∧ ¬ empty.ExactlyOne db call :=
  ⟨fun {_ _} h => False.elim h, fun h => h.exists.elim fun _ seen => seen⟩

-- The unique checked outcome can be a scope rejection or a defined statement error.
example (exec : Executor p) (request : CheckedRequest p.Ref) :
    Ext.ExactlyOne (CheckedRequest.denote exec.denote) db request := by
  rw [← exec.check_eq]
  exact ⟨exec.check db request, rfl, fun _ h => h.symm⟩

-- Host refinement compares both checked outcomes and UB reasons.
example {s t : Ext (Connection p) (Invocation p.Ref) (Outcome p)} (h : s ≤ t) :
    HostRequest.explicit s ≤ HostRequest.explicit t :=
  HostRequest.explicit_refines (Ext.le_iff_refines.mp h)

end Silmaril.SQLite.Relational
