module

import Silmaril.Machine.DriverBag.Inlining.Thms

namespace Silmaril.Machine.DriverBag.Inlining.Checks

open Silmaril.Semantics.TrackA.Interaction (Signature)

private abbrev Actions : Signature := ⟨Nat, fun _ => Bool⟩
private abbrev Base : Signature := ⟨Nat, fun _ => Nat⟩
private abbrev Exports : Signature := ⟨Unit, fun _ => Bool⟩
private abbrev Event := Nat × Nat
private abbrev Visible := TraceEvent Nat Actions Event

private def env : Behavior Base Nat Event where
  returns q w log reply final := log = [(q, w)] ∧ reply = w + q ∧ final = w + 1
  total _ _ := True
  hasReturn {q} {w} _ := ⟨[(q, w)], w + q, w + 1, rfl, rfl, rfl⟩

private def bindings : Bindings Nat Actions Base :=
  fun q => .call q.2 fun reply => .ret (reply != 0)

private def caller : DriverBag.Program (Located Nat Actions) (Bool × Unit) :=
  .call (11, 3) fun first => .call (22, 3) fun second => .ret (first && second, ())

private def bag : DriverBag.ProgramBag Exports (Located Nat Actions) Unit :=
  ⟨fun _ _ => caller⟩

private def mark (site : Nat) : Visible := .inr ⟨(site, 3), true⟩

private def fullLog : List Visible := [.inl (3, 0), mark 11, .inl (3, 1), mark 22]

private theorem invokes (site w : Nat) :
    (bindings.link (TraceEvent.effects env) TraceEvent.marker).returns (site, 3) w
      [.inl (3, w), mark site] true (w + 1) := by
  refine ⟨[.inl (3, w)], ?_, rfl⟩
  exact DriverBag.Program.Runs.call (env := TraceEvent.effects (Site := Nat) (Actions := Actions) env)
    (q := 3) (reply := w + 3) (mid := w + 1) (batch := [.inl (3, w)]) (log := [])
    (next := fun result => .ret (result != 0)) ⟨[(3, w)], ⟨rfl, rfl, rfl⟩, rfl⟩ .ret

private theorem linkedRun :
    caller.Runs (bindings.link (TraceEvent.effects env) TraceEvent.marker) 0 fullLog (true, ()) 2 := by
  unfold caller fullLog
  let linked := bindings.link (TraceEvent.effects env) TraceEvent.marker
  exact DriverBag.Program.Runs.call (env := linked)
    (q := (11, 3)) (reply := true) (log := [.inl (3, 1), mark 22]) (invokes 11 0)
    (DriverBag.Program.Runs.call (env := linked) (q := (22, 3))
      (next := fun second => .ret (true && second, ()))
      (reply := true) (batch := [.inl (3, 1), mark 22]) (log := []) (invokes 22 1) .ret)

/-- Two sites pass the same typed argument to the same provider. Site 11
executes its spliced body while site 22 still carries its boundary receipt. -/
example : (Program.inline bindings {11} caller).Runs
    (bindings.linked (TraceEvent.effects env) TraceEvent.marker) 0
    [.inl (3, 0), .inl (3, 1), mark 22] (true, ()) 2 :=
  Program.inline_visible_runs_iff.mpr ⟨fullLog, linkedRun, rfl⟩

/-- There is no run of the transformed syntax that still reports site 11. -/
example : ¬ (Program.inline bindings {11} caller).Runs
    (bindings.linked (TraceEvent.effects env) TraceEvent.marker) 0 fullLog (true, ()) 2 := by
  intro run
  obtain ⟨log, _, same⟩ := Program.inline_visible_runs_iff.mp run
  have present : mark 11 ∈ TraceEvent.hide ({11} : Finset Nat) log := same ▸ (by simp [fullLog])
  have keep := (List.mem_filter.mp present).2
  simp [TraceEvent.keep, mark] at keep

example : Refines
    ((ProgramBag.inline bag bindings {11}).behavior (bindings.linked env fun _ _ => []))
    (bag.behavior (bindings.link env fun _ _ => [])) Eq :=
  ProgramBag.inline_refines bag bindings env {11}

example : TraceEvent.hide ({11} ∪ {22}) fullLog = [.inl (3, 0), .inl (3, 1)] := by
  rw [TraceEvent.hide_union ({11} : Finset Nat) {22}]
  rfl

#print axioms Program.inline_runs_iff
#print axioms Program.inline_total_iff
#print axioms ProgramBag.inline_refines
#print axioms Program.inline_visible_runs_iff
#print axioms TraceEvent.keep_union
#print axioms TraceEvent.keep_inter
#print axioms TraceEvent.hide_union

end Silmaril.Machine.DriverBag.Inlining.Checks
