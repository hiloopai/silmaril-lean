module

public import Silmaril.SSA.Analysis.Calls.Defs
public import Silmaril.SSA.Analysis.Thms
import Silmaril.Proofs.SSA.Analysis.Calls.Run

/-! # Connecting residual certificates to Neel Krishnaswami's typed SSA
under the SimpleProfiles call interpretation -/

public section

namespace Silmaril.SSA.Analysis.Calls

open SimpleProfiles CallsABI

variable {env : Env} {α W E : Type} {m : Model W E}
variable {root p : Tree (wrappers env) α} {pre : W → Prop}
variable {w w' : W} {log tr : List E} {a : α}

/-- Execute the remainder of an already reached wrapper. -/
theorem extends_run (r : Reachable (flow m root pre) p (log, w))
    (run : p.runCalls m w tr a w') :
    Reachable (flow m root pre) (.done a) (log ++ tr, w') :=
  Proofs.SSA.Analysis.Calls.extends_run r run

/-- A checked invariant applies to every successful execution of the
original interpreter, with the actual trace and post-state. -/
theorem returns_sound {I : Predicate (flow m root pre)} (h : Checked (flow m root pre) I)
    (hw : pre w) (run : root.runCalls m w tr a w') : I (.done a) (tr, w') :=
  reachable_sound h (extends_run (log := []) (.start ⟨rfl, hw⟩) run)

/-- Carry a fact about one cell through arbitrary replies using the
existing call frame. Locations in the write set need fresh evidence. -/
theorem framed {L B : Type} (view : W → L → B) (writes : Site env → L → Prop)
    (frames : ∀ (site : Site env) args, (site.call m args).frames view (writes site))
    (l : L) (outside : ∀ site, ¬writes site l) (Q : B → Prop)
    (initial : ∀ w, pre w → Q (view w l)) :
    Checked (flow m root pre) (fun _ s => Q (view s.2 l)) where
  entry h := initial _ h.2
  edge e {_ _} hs st := by
    obtain ⟨tr, call, _⟩ := st
    exact (frames e.site e.args _ tr _ _ call l (outside e.site)).symm ▸ hs

end Silmaril.SSA.Analysis.Calls
