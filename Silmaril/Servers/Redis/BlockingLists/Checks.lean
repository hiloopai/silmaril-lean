module

import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.BlockingLists.Thms

namespace Silmaril.Servers.Redis.BlockingLists

private def a : Key := [97]
private def b : Key := [98]
private def x : Bytes := [120]
private def y : Bytes := [121]
private def initial : Scheduler := .initial (fun _ => none)

private def both : Pop := { side := .left, first := a, more := [b] }
private def onlyA : Pop := { side := .right, first := a }
private def registered (id client : Nat) (request : Pop) : Waiter :=
  ⟨id, client, request, request.deadline 0⟩
private def pushB : Pushes := [(10, ⟨.right, b, y, []⟩)]
private def pushA : Pushes := [(11, ⟨.left, a, x, []⟩)]
private def replyB : DataOp := ⟨10, .inr (.rpush b y []), .ok (.integer 1)⟩
private def replyA : DataOp := ⟨11, .inl (.lpush a x []), .ok (.integer 1)⟩

-- With both keys present, argv order wins even though b was created first.
example : ∃ next, Steps initial [.pushed [replyB, replyA], .popped 0 1 both none a x] next :=
  ⟨_, .cons (.push initial 0 (pushB ++ pushA) rfl rfl (by decide))
      (.cons (.immediate _ 1 both a x _ rfl rfl rfl rfl) (.nil _))⟩

-- The same pushes as two top-level commands. The b signal drains before the a push.
example : ∃ next, Steps initial
    [.parked 0 1, .pushed [replyB], .popped 0 1 both (some b) b y,
      .dropReady b, .pushed [replyA]] next :=
  ⟨_, .cons (.park initial 1 both rfl rfl rfl) <|
      .cons (.push _ 0 pushB rfl rfl (by decide)) <|
      .cons (.wake _ b [] (registered 0 1 both) b y _ rfl rfl rfl rfl) <|
      .cons (.dropReady _ b [] rfl rfl) <|
      .cons (.push _ 0 pushA rfl rfl (by decide)) (.nil _)⟩

-- In one EXEC, b's signal selects the newer multi-key waiter. The reexecution
-- pops a in argv order and leaves the older a-only waiter parked.
example : ∃ next, Steps initial
    [.parked 0 1, .parked 1 2, .pushed [replyB, replyA],
      .popped 1 2 both (some b) a x, .dropReady b, .dropReady a] next ∧
      next.waiting.map Waiter.id = [0] ∧ next.store b = some (.list y []) :=
  ⟨_, .cons (.park initial 1 onlyA rfl rfl rfl) <|
      .cons (.park _ 2 both rfl rfl rfl) <|
      .cons (.push _ 0 (pushB ++ pushA) rfl rfl (by decide)) <|
      .cons (.wake _ b [a] (registered 1 2 both) a x _ rfl rfl rfl rfl) <|
      .cons (.dropReady _ b [a] rfl rfl) <|
      .cons (.dropReady _ a [] rfl rfl) (.nil _),
    by rfl, by rfl⟩

private def finite : Pop := { both with seconds := 1 }

-- A timer poll past the deadline consumes the request. Later cancellation misses
-- and the subsequent producer keeps its data.
example : ∃ next, Steps initial
    [.parked 0 1, .clock 1001, .timeout 0 1, .cancel 0 1 none, .pushed [replyB]] next ∧
      next.store b = some (.list y []) :=
  ⟨_, .cons (.park initial 1 finite rfl rfl rfl) <|
      .cons (.clock _ 1001 rfl (Nat.zero_le _)) <|
      .cons (.timeout _ (registered 0 1 finite) rfl rfl) <|
      .cons (.cancel _ 0 1 rfl rfl) <|
      .cons (.push _ 0 pushB rfl rfl (by decide)) (.nil _),
    by rfl⟩

-- At the exact deadline a poll has no due waiter. The next dispatch can serve it.
example : ∃ atDeadline next,
    Steps initial [.parked 0 1, .clock 1000] atDeadline ∧ atDeadline.due = [] ∧
      Steps atDeadline [.pushed [replyB], .popped 0 1 finite (some b) b y, .dropReady b] next :=
  ⟨_, _, .cons (.park initial 1 finite rfl rfl rfl)
      (.cons (.clock _ 1000 rfl (Nat.zero_le _)) (.nil _)),
    rfl, .cons (.push _ 0 pushB rfl rfl (by decide)) <|
      .cons (.wake _ b [] (registered 0 1 finite) b y _ rfl rfl rfl rfl) <|
      .cons (.dropReady _ b [] rfl rfl) (.nil _)⟩

-- Passing the deadline is insufficient if command dispatch precedes the timer poll.
example : ∃ next, Steps initial
    [.parked 0 1, .clock 1001, .pushed [replyB], .popped 0 1 finite (some b) b y,
      .dropReady b, .cancel 0 1 none] next :=
  ⟨_, .cons (.park initial 1 finite rfl rfl rfl) <|
      .cons (.clock _ 1001 rfl (Nat.zero_le _)) <|
      .cons (.push _ 0 pushB rfl rfl (by decide)) <|
      .cons (.wake _ b [] (registered 0 1 finite) b y _ rfl rfl rfl rfl) <|
      .cons (.dropReady _ b [] rfl rfl) <|
      .cons (.cancel _ 0 1 rfl rfl) (.nil _)⟩

example : (Event.timeout 0 1).popReply = some .nullArray := rfl

example : (Event.popped 0 1 both (some b) b y).popReply = some (.array [.bulk b, .bulk y]) := rfl

end Silmaril.Servers.Redis.BlockingLists
