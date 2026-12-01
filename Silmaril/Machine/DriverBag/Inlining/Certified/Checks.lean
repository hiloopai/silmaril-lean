module

import Silmaril.Machine.DriverBag.Inlining.Certified.Thms

namespace Silmaril.Machine.DriverBag.InliningChecks

open Silmaril.Semantics.TrackA.Interaction (Signature)

inductive Action where
  | scan (token : Nat)
  | finish (token : Nat)
  | announce (token : Nat)

inductive Primitive where
  | read (token : Nat)
  | charge (amount : Nat)
  | flush (token : Nat)

inductive Group where
  | scan | finish | announce

inductive Event where
  | read (token : Nat) (reply : Bool)
  | charge (amount : Nat)
  | flushed (token : Nat)
  | announced (token : Nat)

abbrev actions : Signature :=
  ⟨Action, fun | .scan _ => Bool | .finish _ => Nat | .announce _ => Unit⟩

abbrev residual : Signature :=
  ⟨Primitive, fun | .read _ => Bool | .charge _ => Unit | .flush _ => Nat⟩

abbrev exports : Signature := ⟨Nat, fun _ => Option Nat⟩
abbrev World := Nat × Nat -- counter and caller-owned frame
abbrev Driver := ProgramBag exports (LinkedImports actions residual) Nat

def charge (token : Nat) (reply : Bool) : Nat := token + if reply then 2 else 1

def primitives (ready : Bool) : Behavior residual World Event where
  returns
    | .read n => fun s log reply final => log = [.read n reply] ∧ final = (s.1 + 1, s.2)
    | .charge n => fun s log _ final => log = [.charge n] ∧ final = (s.1 + n, s.2)
    | .flush n => fun s log reply final =>
      ready = true ∧ log = [.flushed n] ∧ reply = s.1 + n ∧ final = (0, s.2)
  total
    | .read _, _ | .charge _, _ => True
    | .flush _, _ => ready = true
  hasReturn {q s} h := by
    cases q with
    | read n => exact ⟨[.read n false], false, (s.1 + 1, s.2), rfl, rfl⟩
    | charge n => exact ⟨[.charge n], (), (s.1 + n, s.2), rfl, rfl⟩
    | flush n => exact ⟨[.flushed n], s.1 + n, (0, s.2), h, rfl, rfl, rfl⟩

/-- The linked actions have a direct interpretation, independent of their code. -/
def linkedActions (ready : Bool) : Behavior actions World Event where
  returns
    | .scan n => fun s log reply final =>
      log = [.read n reply, .charge (charge n reply)] ∧ final = (s.1 + 1 + charge n reply, s.2)
    | .finish n => (primitives ready).returns (.flush n)
    | .announce n => fun s log _ final => log = [.announced n] ∧ final = s
  total
    | .scan _, _ | .announce _, _ => True
    | .finish _, _ => ready = true
  hasReturn {q s} h := by
    cases q with
    | scan n => exact ⟨[.read n false, .charge (charge n false)], false, _, rfl, rfl⟩
    | finish n => exact (primitives ready).hasReturn (q := .flush n) h
    | announce n => exact ⟨[.announced n], (), s, rfl, rfl⟩

def code : (q : actions.Request) → Program residual (actions.Response q)
  | .scan n => .call (.read n) fun bit => .call (.charge (charge n bit)) fun _ => .ret bit
  | .finish n => .call (.flush n) .ret
  | .announce _ => .ret ()

def installation (ready : Bool) : ActionProvider actions residual Group World Event where
  actions := linkedActions ready
  residual := primitives ready
  group
    | .scan _ => .scan
    | .finish _ => .finish
    | .announce _ => .announce
  prerequisite g required := g = .finish ∧ required = .scan
  body := code

private theorem scan_certified (ready : Bool) : (installation ready).Certified .scan where
  returns := by
    intro q group w log reply final
    cases q with
    | scan n =>
      constructor
      · intro run
        cases run with
        | call read rest =>
          obtain ⟨rfl, rfl⟩ := read
          cases rest with
          | call debit done =>
            obtain ⟨rfl, rfl⟩ := debit
            cases done
            exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact Program.Runs.call (env := primitives ready) (q := Primitive.read n)
          (batch := [.read n reply]) (mid := (w.1 + 1, w.2)) ⟨rfl, rfl⟩
          (Program.Runs.call (env := primitives ready) (q := Primitive.charge (charge n reply))
            (reply := ()) ⟨rfl, rfl⟩ .ret)
    | finish _ | announce _ => cases group
  total := by
    intro q group w
    cases q with
    | scan n =>
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      change Program.Total (primitives ready) (code (.scan n)) w
      refine Program.Total.call (env := primitives ready) (q := Primitive.read n) trivial ?_
      intro _ bit _ _
      exact Program.Total.call (env := primitives ready) (q := Primitive.charge (charge n bit)) trivial (fun _ => .ret)
    | finish _ | announce _ => cases group

private theorem finish_certified (ready : Bool) : (installation ready).Certified .finish where
  returns := by
    intro q group w log reply final
    cases q with
    | finish n =>
      change Program.Runs (primitives ready) (code (.finish n)) w log reply final ↔
        (primitives ready).returns (.flush n) w log reply final
      constructor
      · intro run
        cases run with
        | call invoke rest =>
          cases rest
          simpa only [List.append_nil] using invoke
      · intro invoke
        simpa [code] using
          (Program.Runs.call (env := primitives ready) (q := Primitive.flush n) (next := .ret) invoke .ret)
    | scan _ | announce _ => cases group
  total := by
    intro q group w
    cases q with
    | finish n =>
      constructor
      · intro total
        cases total with | call ready _ => exact ready
      · exact fun ready => .call ready (fun _ => .ret)
    | scan _ | announce _ => cases group

private theorem announce_excluded (ready : Bool) (plan : (installation ready).Plan) :
    Group.announce ∉ plan.val := by
  intro selected
  have cert := plan.property.1 _ selected
  have run := (cert.returns (.announce 1) rfl (0, 0) [.announced 1] () (0, 0)).mpr ⟨rfl, rfl⟩
  cases run

private theorem finish_requires_scan (ready : Bool) (plan : (installation ready).Plan) :
    Group.finish ∈ plan.val → Group.scan ∈ plan.val :=
  fun selected => plan.property.2 _ selected _ ⟨rfl, rfl⟩

def scanPlan (ready : Bool) : (installation ready).Plan :=
  ⟨{g | g = .scan}, fun g h => h ▸ scan_certified ready, fun g h _ dep => by
    change g = Group.scan at h
    subst g
    cases dep.1⟩

def fullPlan (ready : Bool) : (installation ready).Plan :=
  ⟨{g | g = .scan ∨ g = .finish}, fun _ h =>
    h.elim (fun h => h ▸ scan_certified ready) (fun h => h ▸ finish_certified ready),
    fun _ _ _ dep => Or.inl dep.2⟩

example (ready : Bool) : scanPlan ready ⊓ fullPlan ready = scanPlan ready :=
  inf_eq_left.mpr (fun _ => Or.inl)

example (ready : Bool) : scanPlan ready ⊔ fullPlan ready = fullPlan ready :=
  sup_eq_right.mpr (fun _ => Or.inl)

def afterScan (token cursor : Nat) (bit : Bool) :
    Program (LinkedImports actions residual) (Option Nat × Nat) :=
  if bit then .call (.inl (.finish token)) fun (n : Nat) => .ret (some n, cursor + n)
  else .ret (none, cursor + 1)

def driver : Driver where
  body n cursor := .call (.inl (.scan n)) (afterScan n cursor)

def mixed : Driver where
  body n cursor := .call (.inr (.read n)) fun bit =>
    .call (.inr (.charge (charge n bit))) fun _ => afterScan n cursor bit

theorem mixed_inlines (ready : Bool) : (installation ready).Inlines driver (scanPlan ready) mixed := by
  change mixed = (installation ready).inline (scanPlan ready) driver
  refine congrArg ProgramBag.mk ?_
  funext n cursor
  change mixed.body n cursor = (installation ready).inlineProgram (scanPlan ready)
    (.call (.inl (.scan n)) (afterScan n cursor))
  have yes : (installation ready).group (.scan n) ∈ (scanPlan ready).val := rfl
  have no : (installation ready).group (.finish n) ∉ (scanPlan ready).val := by
    intro impossible
    cases impossible
  rw [ActionProvider.inlineProgram.eq_2 (installation ready) (scanPlan ready) (.scan n) (afterScan n cursor), ite_eq_left yes]
  change mixed.body n cursor = (code (.scan n)).spliceResidual
    (fun bit => (installation ready).inlineProgram (scanPlan ready) (afterScan n cursor bit))
  simp only [mixed, code, Program.spliceResidual]
  refine congrArg (Program.call (Imports := LinkedImports actions residual) (.inr (.read n))) ?_
  funext bit
  refine congrArg (Program.call (Imports := LinkedImports actions residual) (.inr (.charge (charge n bit)))) ?_
  funext _
  cases bit
  · rfl
  · let resume : (LinkedImports actions residual).Response (.inl (.finish n)) →
        Program (LinkedImports actions residual) (Option Nat × Nat) :=
      fun a => .ret (some a, Nat.add cursor a)
    have kept := ActionProvider.inlineProgram.eq_2 (installation ready) (scanPlan ready) (.finish n) resume
    rw [ite_eq_right no] at kept
    exact kept.symm

example (ready : Bool) : (installation ready).Inlines driver (fullPlan ready)
    ((installation ready).inline (fullPlan ready) mixed) := by
  have composed := (mixed_inlines ready).trans (right := fullPlan ready) rfl
  rwa [sup_eq_right.mpr (fun _ => Or.inl)] at composed

private theorem scan_run (ready reply : Bool) (frame : Nat) :
    (installation ready).actions.returns (.scan 3) (0, frame)
      [.read 3 reply, .charge (charge 3 reply)] reply (1 + charge 3 reply, frame) :=
  ⟨rfl, rfl⟩

example (frame : Nat) : mixed.Returns (installation true).link 3 (10, (0, frame))
    [.read 3 true, .charge 5, .flushed 3] (some 9) (19, (0, frame)) := by
  apply (mixed_inlines true).returns.mpr
  exact Program.Runs.call (env := (installation true).link) (q := .inl (.scan 3)) (scan_run true true frame)
    (Program.Runs.call (env := (installation true).link) (q := .inl (.finish 3))
      (batch := [.flushed 3]) (reply := (9 : Nat)) ⟨rfl, rfl, rfl, rfl⟩ .ret)

example (frame : Nat) : (mixed.behavior (installation true).link).total 3 (10, (0, frame)) := by
  apply (mixed_inlines true).total.mpr
  refine Program.Total.call (env := (installation true).link) (q := .inl (.scan 3)) trivial ?_
  intro _ bit _ _
  cases bit
  · exact .ret
  · exact .call rfl (fun _ => .ret)

/-- A finite early return does not certify progress when the other reply
reaches an unselected import whose progress precondition fails. -/
example (frame : Nat) :
    mixed.Returns (installation false).link 3 (10, (0, frame))
      [.read 3 false, .charge 4] none (11, (5, frame)) ∧
    ¬ (mixed.behavior (installation false).link).total 3 (10, (0, frame)) := by
  constructor
  · apply (mixed_inlines false).returns.mpr
    change Program.Runs (installation false).link (driver.body 3 10) (0, frame)
      [.read 3 false, .charge 4] (none, 11) (5, frame)
    simpa [driver, charge] using
      (Program.Runs.call (env := (installation false).link) (q := .inl (.scan 3))
        (next := afterScan 3 10) (scan_run false false frame) Program.Runs.ret)
  · intro progress
    have total := (mixed_inlines false).total.mp progress
    change Program.Total (installation false).link (driver.body 3 10) (0, frame) at total
    cases total with
    | call _ rest =>
      have finish := rest (scan_run false true frame)
      cases finish with | call ready _ => cases ready

#print axioms ActionProvider.plans
#print axioms ActionProvider.inlineProgram_runs
#print axioms ActionProvider.inlineProgram_total
#print axioms ActionProvider.Inlines.returns
#print axioms ActionProvider.Inlines.total
#print axioms ActionProvider.Inlines.refines
#print axioms ActionProvider.Plan.mem_inf
#print axioms ActionProvider.Plan.mem_sup
#print axioms ActionProvider.inline_sup
#print axioms ActionProvider.Inlines.trans
#print axioms mixed_inlines

end Silmaril.Machine.DriverBag.InliningChecks
