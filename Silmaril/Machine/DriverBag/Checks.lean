module

import Silmaril.Machine.DriverBag.Thms
import Silmaril.Machine.DriverBag.Lir.Thms

namespace Silmaril.Machine.DriverBag.Checks

open Silmaril.Semantics.TrackA.Interaction (Signature)

inductive Action where
  | check (token : Nat)
  | eof (token : Nat)

inductive Event where
  | seen (token : Nat)
  | ended (token : Nat)

abbrev imports : Signature :=
  ⟨Action, fun | .check _ => Bool | .eof _ => Nat⟩

abbrev exports : Signature :=
  ⟨Nat, fun _ => Option Nat⟩

def actions : Contract imports Nat Event where
  requires
    | .check n, w => 0 < n ∧ w = 0
    | .eof n, w => 0 < n ∧ w = n
  allows
    | .check n, _, log, _, after => log = [.seen n] ∧ after = n
    | .eof n, _, log, reply, after => log = [.ended n] ∧ reply = n + 1 ∧ after = 0

def client : Contract exports Nat Event where
  requires n w := 0 < n ∧ w = 0
  allows n _ log reply after :=
    (log = [.seen n] ∧ reply = none ∧ after = n) ∨
    (log = [.seen n, .ended n] ∧ reply = some (n + 1) ∧ after = 0)

def driver : ProgramBag exports imports Unit where
  body n _ := .call (.check n) fun
    | false => .ret (none, ())
    | true => .call (.eof n) fun reply => .ret (some reply, ())

variable {World : Type}

/-- The abstract driver's two paths are defined directly by local provider
transitions. This relation is independent of both the program and the client. -/
inductive AbstractRun (env : Behavior imports World Event) (n : Nat) (w : World) :
    List Event → Option Nat → World → Prop where
  | stop {batch mid} : env.returns (.check n) w batch false mid → AbstractRun env n w batch none mid
  | eof {batch tail mid reply final} :
    env.returns (.check n) w batch true mid → env.returns (.eof n) mid tail reply final →
    AbstractRun env n w (batch ++ tail) (some reply) final

def abstract : AbstractBag exports imports Unit World Event where
  behavior env :=
    { returns := fun n s log reply final => AbstractRun env n s.2 log reply final.2
      total := fun n s => env.total (.check n) s.2 ∧
        ∀ batch mid, env.returns (.check n) s.2 batch true mid → env.total (.eof n) mid
      hasReturn := by
        intro n s h
        obtain ⟨batch, reply, mid, check⟩ := env.hasReturn h.1
        cases reply with
        | false => exact ⟨batch, none, ((), mid), .stop check⟩
        | true =>
          obtain ⟨tail, result, final, eof⟩ := env.hasReturn (h.2 batch mid check)
          exact ⟨batch ++ tail, some result, ((), final), .eof check eof⟩ }

theorem driver_refines_abstract (env : Behavior imports World Event) :
    Refines (driver.behavior env) (abstract.behavior env) Eq where
  returns := by
    intro n s t log reply final same run
    subst t
    change Program.Runs env (driver.body n s.1) s.2 log (reply, final.1) final.2 at run
    cases run with
    | call check rest =>
      rename_i decision
      cases decision
      · cases rest
        refine ⟨final, ?_, rfl⟩
        rw [List.append_nil]
        exact .stop check
      · cases rest with
        | call eof done =>
          cases done
          refine ⟨final, ?_, rfl⟩
          rw [List.append_nil]
          exact .eof check eof
  progress := by
    intro n s t same total
    subst t
    refine .call total.1 ?_
    intro batch reply mid check
    cases reply
    · exact .ret
    · exact .call (total.2 batch mid check) (fun _ => .ret)

theorem abstract_correct {env : Behavior imports World Event} {rep : World → Nat → Prop}
    (localCorrect : actions.Correct env rep) :
    client.Correct (abstract.behavior env) (fun s v => rep s.2 v) where
  returns := by
    intro n s v _ _ final related ready run
    change AbstractRun env n s.2 _ _ final.2 at run
    cases run with
    | stop check =>
      obtain ⟨_, ⟨rfl, rfl⟩, after⟩ := localCorrect.returns (q := Action.check n) related ready check
      exact ⟨_, Or.inl ⟨rfl, rfl, rfl⟩, after⟩
    | eof check finish =>
      obtain ⟨_, ⟨rfl, rfl⟩, mid⟩ := localCorrect.returns (q := Action.check n) related ready check
      obtain ⟨_, ⟨rfl, rfl, rfl⟩, after⟩ := localCorrect.returns mid
        (show actions.requires (Action.eof _) _ from ⟨ready.1, rfl⟩) finish
      exact ⟨_, Or.inr ⟨rfl, rfl, rfl⟩, after⟩
  progress := by
    intro n s v related ready
    refine ⟨localCorrect.progress related ready, ?_⟩
    intro _ _ check
    obtain ⟨_, ⟨_, rfl⟩, mid⟩ := localCorrect.returns (q := Action.check n) related ready check
    exact localCorrect.progress mid ⟨ready.1, rfl⟩

/-- The EOF precondition uses the state returned by check. Both check replies
must be considered, even though the early stop already gives a finite return. -/
theorem driver_safe {n : Nat} (positive : 0 < n) :
    (driver.body n ()).Safe actions 0 (fun log reply final => client.allows n 0 log reply.1 final) := by
  refine .call ⟨positive, rfl⟩ ?_
  intro batch reply mid allowed
  obtain ⟨rfl, rfl⟩ := allowed
  cases reply
  · exact .ret (Or.inl ⟨rfl, rfl, rfl⟩)
  · refine .call ⟨positive, rfl⟩ ?_
    intro tail result final allowed
    obtain ⟨rfl, rfl, rfl⟩ := allowed
    exact .ret (Or.inr ⟨rfl, rfl, rfl⟩)

def provider (endReady : Bool) : Behavior imports (Nat × Bool) Event where
  returns := fun q s log reply final =>
    (match q with | .check _ => True | .eof _ => endReady = true) ∧
      actions.allows q s.1 log reply final.1 ∧ final.2 = !s.2
  total
    | .check n, s => actions.requires (.check n) s.1
    | .eof n, s => actions.requires (.eof n) s.1 ∧ endReady = true
  hasReturn := by
    intro q s h
    cases q with
    | check n => exact ⟨[.seen n], false, (n, !s.2), trivial, ⟨rfl, rfl⟩, rfl⟩
    | eof n => exact ⟨[.ended n], n + 1, (0, !s.2), h.2, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem provider_correct : actions.Correct (provider true) (fun s v => s.1 = v) where
  returns := by
    intro q s v _ _ final h _ run
    subst v
    exact ⟨final.1, run.2.1, rfl⟩
  progress := by
    intro q s v h ready
    subst v
    cases q
    · exact ready
    · exact ⟨ready, rfl⟩

example : client.Correct (driver.behavior (provider true))
    (fun s v => ∃ t, s = t ∧ t.2.1 = v) :=
  (abstract_correct provider_correct).of_refines (driver_refines_abstract _)

example : Program.Total (provider true) (driver.body 3 ()) (0, false) :=
  (Program.Safe.sound provider_correct (driver_safe (by decide)) rfl).1

example :
    Program.Runs (provider true) (driver.body 3 ()) (0, false) [.seen 3, .ended 3]
      (some 4, ()) (0, false) :=
  Program.Runs.call (env := provider true) (q := Action.check 3) (reply := true)
    (mid := (3, true)) (batch := [.seen 3])
    ⟨trivial, ⟨rfl, rfl⟩, rfl⟩
    (Program.Runs.call (env := provider true) (q := Action.eof 3) (batch := [.ended 3])
      ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ .ret)

example :
    (∃ log reply final, Program.Runs (provider false) (driver.body 3 ()) (0, false) log reply final) ∧
      ¬ Program.Total (provider false) (driver.body 3 ()) (0, false) := by
  refine ⟨⟨[.seen 3], (none, ()), (3, true),
    Program.Runs.call (env := provider false) (q := Action.check 3) (reply := false) (batch := [.seen 3])
      ⟨trivial, ⟨rfl, rfl⟩, rfl⟩ .ret⟩, ?_⟩
  intro total
  cases total with
  | call _ rest =>
    have next := rest (batch := [.seen 3]) (reply := true) (mid := (3, true))
      ⟨trivial, ⟨rfl, rfl⟩, rfl⟩
    cases next with
    | call progress _ => cases progress.2

#print axioms Program.Total.hasReturn
#print axioms Program.Safe.sound
#print axioms Refines.trans
#print axioms Contract.Correct.of_refines
#print axioms LirValidation.sound
#print axioms abstract_correct
#print axioms driver_refines_abstract
#print axioms driver_safe

end Silmaril.Machine.DriverBag.Checks
