module

import Silmaril.Formats.Lemon.Runtime.Actions.Defs
import Silmaril.Formats.Lemon.Runtime.TokenSource.Defs
import Silmaril.Semantics.Tokens.Driver.Operations.Defs

namespace Silmaril.Formats.Lemon.Runtime.Actions.Tests

open Silmaril.Semantics.FunctionBag

private abbrev Sig := signature Unit Unit Unit Unit Unit Unit Nat
private abbrev Call := Receipt Unit Unit Unit Unit Unit Unit Nat Nat Nat

private def spec : Contract Unit Unit Unit Unit Unit Unit Nat Nat Nat where
  admits
    | .accept .., world => world = 0
    | _, _ => False
  post
    | .accept .., before, (), after, events => before < after ∧ events = [after]
    | _, _, _, _, _ => False

private def execute (request : Sig.Request) (world : Nat) :
    Option (Sig.Response request × Nat × List Nat) :=
  match request with
  | .accept .. => some ((), world + 1, [world + 1])
  | _ => none

private def run : Operations.Runner Sig Nat (fun _ => Nat) Empty :=
  fun request before reply after events calls =>
    execute request before = some (reply, after, events) ∧ calls = []

private theorem valid : Operations.Runner.Satisfies run spec where
  sound := by
    intro request before reply after events calls ready returned
    cases request <;> try contradiction
    rcases reply with ⟨⟩
    obtain ⟨returned, _⟩ := returned
    simp [execute] at returned
    obtain ⟨rfl, rfl⟩ := returned
    exact ⟨Nat.lt_succ_self _, rfl⟩
  total := by
    intro request before ready
    cases request <;> try contradiction
    exact ⟨(), before + 1, [before + 1], [], rfl, rfl⟩

private def accepted : Call := ⟨.accept () (), 0, (), 1, [1]⟩

private theorem acceptedRuns : run accepted.request accepted.before accepted.reply
    accepted.after accepted.events [] :=
  ⟨rfl, rfl⟩

private def machine : Machine Unit Unit Unit Unit Nat where
  initial := ()
  decide
    | _, .eof _ => .accept
    | _, .token .. => .invalid
  shiftValue _ := 0
  lhs _ := ()
  goto _ _ := ()

private def before : Parser Unit Unit Unit Unit Nat × Nat :=
  (⟨(), none, [⟨(), (), 17⟩]⟩, 0)

private def after : Parser Unit Unit Unit Unit Nat × Nat :=
  (⟨(), some (), []⟩, 1)

private abbrev PushEffect := Event Unit Unit Nat

-- The parser's EOF path calls a typed action and exposes the ordinary Lemon events.
-- The actual action receipt stays available alongside that public return.
private def parserBag :
    Silmaril.Tokens.Driver.BagRunner (Parser Unit Unit Unit Unit Nat × Nat)
      Unit Empty Unit Unit Empty PushEffect Call
  | .next => fun _ _ _ _ _ => False
  | .push input => fun entry result final events calls =>
    let call : Call := ⟨.accept () (), entry.2, (), final.2, [final.2]⟩
    TokenSource.push machine (handler (Operations.Runner.project run)) 2 1
      (fun _ => ⟨(), (), ()⟩) () () input entry result final events ∧
    run call.request call.before call.reply call.after call.events [] ∧
    events = [.accept, .effect final.2] ∧ calls = [call]

private theorem eofPush : parserBag (.push none) before .accepted after
    [.accept, .effect 1] [accepted] := by
  refine ⟨⟨.accepted, rfl, 1, Nat.le_refl 1, by decide, ?_⟩, acceptedRuns, rfl, rfl⟩
  refine ⟨⟨.accepted, [], 1, [.accept, .effect 1]⟩,
    .stop (.accept (effects := [1]) ?_ ?_), rfl⟩
  · rfl
  · exact ⟨[], acceptedRuns⟩

example : parserBag.push none before .accepted after [.accept, .effect 1] :=
  ⟨[accepted], eofPush⟩

private theorem importsValid :
    Operations.Runner.RespectsImports parserBag (fun _ entry => entry.2 = 0) spec := by
  intro request entry reply final events calls ready returned receipt member
  cases request with
  | next => exact False.elim returned
  | push token =>
    obtain ⟨_, action, _, receipts⟩ := returned
    rw [receipts, List.mem_singleton] at member
    subst receipt
    exact ⟨ready, valid.sound (show spec.admits (.accept () ()) entry.2 from ready) action⟩

example : Operations.Receipt.Valid spec accepted :=
  importsValid rfl eofPush accepted (by simp)

end Silmaril.Formats.Lemon.Runtime.Actions.Tests
