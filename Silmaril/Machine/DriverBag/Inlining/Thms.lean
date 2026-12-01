module

public import Silmaril.Machine.DriverBag.Inlining.Defs
import Silmaril.Proofs.Machine.DriverBag.Inlining.Sound
import Silmaril.Proofs.Machine.DriverBag.Inlining.Trace

public section

namespace Silmaril.Machine.DriverBag.Inlining

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Site A World Event : Type} [DecidableEq Site] {Actions Base Exports : Signature.{0, 0}}
variable {bind : Bindings Site Actions Base} {env : Behavior Base World Event}
variable {mark : Mark Site Actions Event} {selected : Finset Site}
variable {p : DriverBag.Program (Located Site Actions) A}

/-- Exactly the same returns, with wrapper observations omitted at selected sites. -/
theorem Program.inline_runs_iff {w log a final} :
    (Program.inline bind selected p).Runs (bind.linked env mark) w log a final ↔
      p.Runs (bind.link env (Mark.hide selected mark)) w log a final :=
  Proofs.inline_runs

/-- Normal completion is preserved in both directions, including the
continuation obligation for every possible provider return. -/
theorem Program.inline_total_iff {w} :
    (Program.inline bind selected p).Total (bind.linked env mark) w ↔
      p.Total (bind.link env (Mark.hide selected mark)) w :=
  Proofs.inline_total

/-- Ordinary observations give the C4 refinement interface for transferring
client correctness from the linked original bag. -/
theorem ProgramBag.inline_refines {Private : Type} (bag : DriverBag.ProgramBag Exports (Located Site Actions) Private)
    (bind : Bindings Site Actions Base) (env : Behavior Base World Event) (selected : Finset Site) :
    Refines ((ProgramBag.inline bag bind selected).behavior (bind.linked env fun _ _ => []))
      (bag.behavior (bind.link env fun _ _ => [])) Eq :=
  Proofs.refines bag bind env selected

/-- With completed-call observations, the possible traces of inlined returns
are precisely the projections of linked returns with the same result and world. -/
theorem Program.inline_visible_runs_iff {w log a final} :
    (Program.inline bind selected p).Runs (bind.linked (TraceEvent.effects env) TraceEvent.marker) w log a final ↔
      ∃ full, p.Runs (bind.link (TraceEvent.effects env) TraceEvent.marker) w full a final ∧
        log = TraceEvent.hide selected full :=
  Proofs.inline_runs.trans Proofs.masked_runs

/-- The join of hidden-site masks keeps an observation only if both masks do. -/
theorem TraceEvent.keep_union (first second : Finset Site) (e : TraceEvent Site Actions Event) :
    TraceEvent.keep (first ∪ second) e = (TraceEvent.keep first e && TraceEvent.keep second e) :=
  Proofs.keep_union first second e

/-- The meet of hidden-site masks keeps an observation if either mask does. -/
theorem TraceEvent.keep_inter (first second : Finset Site) (e : TraceEvent Site Actions Event) :
    TraceEvent.keep (first ∩ second) e = (TraceEvent.keep first e || TraceEvent.keep second e) :=
  Proofs.keep_inter first second e

/-- Masking with the join is equivalent to applying both masks in succession. -/
theorem TraceEvent.hide_union (first second : Finset Site) (log : List (TraceEvent Site Actions Event)) :
    TraceEvent.hide (first ∪ second) log = TraceEvent.hide second (TraceEvent.hide first log) :=
  Proofs.hide_union first second log

end Silmaril.Machine.DriverBag.Inlining
