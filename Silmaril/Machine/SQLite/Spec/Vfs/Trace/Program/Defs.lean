module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs

/-! # Traces of free VFS programs

This module connects the finite free operation trees `Free N α` of
`Silmaril.Machine.SQLite.Spec.Vfs` (#9716) to the finite event traces
`Trace N = List (Event N)` of `Spec.Vfs.Trace`.

## Two trace semantics, kept apart

* `Free.Runs p t a` — **complete** trace-and-return: `p` performs exactly the
  operations of `t`, receives exactly the recorded responses, and then returns `a`.
* `Free.Prefix p t` — **prefix** semantics: `t` is a finite observation of `p` so
  far; `p` may still be waiting for further responses after `t`.

Every complete trace is a prefix trace; prefix traces are closed under taking
prefixes; a complete trace has no proper extension that is still a prefix trace.

## Dependent response matching

An event `⟨o', r⟩` answers an operation `o` only when `o' = o`; the response is then
re-typed at `o.Resp` by `Event.respFor?`, which matches constructors so that no cast
is needed. This is what makes `Free.resume`/`Free.replay` (a deterministic,
executable trace interpreter) sound and complete for `Runs` and `Prefix`.

## Effect logging

`Free.foldTrace h` runs a program through any handler `h` and also returns the
trace of performed operations with their actual responses. `logHandler h` is the
same instrumentation phrased as a handler for the existing `Free.fold` over
`StateT (Trace N) m`. Both erase to `Free.fold h` (see `Trace/Program/Thms`).

## Replay against a deterministic state handler

`StepHandler N σ` is a deterministic one-step semantics `σ → (o : Op N) → o.Resp × σ`;
`storeStep` is one. `Trace.Replays step s t s'` says that `t` is exactly what `step`
answers from `s`, ending in `s'`. It mirrors `Silmaril.Machine.SqliteVfs.Trace.Valid`
(the request/handle-level relation) at the level of the handle-free data plane, and is
generic in `step` so that store models can instantiate it without importing this
module's proofs.

## Trace sets

`Free.returning p a`, `Free.complete p` and `Free.prefixes p` are the corresponding
`TraceSet N`s. Complete traces of `p >>= f` are `TraceSet.concat`s of complete traces
of `p` and of `f a`; renaming a program takes the `TraceSet.image` of its trace sets.

## Relation to existing work

* `Silmaril.Machine.SqliteVfs.Trace.Valid` is the same replay shape over the
  handle-level `Request`/`Exchange` interface; `Trace.Replays` is its analogue over
  handle-free `Op N` with a name parameter.
* `Silmaril.Elgot.ITree.HasTrace` (`Silmaril/Semantics/ITree/Trace`) gives traces of coinductive
  interaction trees; `Free.Runs`/`Free.Prefix` are the finite, inductive
  specialisation for the VFS signature, with responses typed by `Op.Resp`.
* `Free.fold_simulation` (Spec.Vfs) is recovered at trace level by
  `Free.run_foldTrace_storeHandler_mapName`, which also renames the log.

## Limits

* Only the data-plane operations of `Op` (read, write, fileSize) are covered; open,
  close, truncate, sync and locking remain in `Silmaril.Machine.SqliteVfs`.
* `Free` is finite and inductive: there are no divergent programs and no infinite
  traces. Prefix semantics is the finite-observation view of such programs.
* No bridge to `Silmaril.Machine.SQLite.PageOps` (#9730) is given here.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

variable {N N' σ α β : Type}

/-! ## Dependent response matching -/

/-- If the event `e` is an occurrence of the operation `o`, its response re-typed at
`o.Resp`; otherwise `none`. Constructors are matched so that both response types
reduce to the same type and no cast is needed. -/
def Event.respFor? [DecidableEq N] : Event N → (o : Op N) → Option o.Resp
  | ⟨.read n p off cnt, r⟩, .read n' p' off' cnt' =>
    if n = n' ∧ p = p' ∧ off = off' ∧ cnt = cnt' then some r else none
  | ⟨.write n p off d, r⟩, .write n' p' off' d' =>
    if n = n' ∧ p = p' ∧ off = off' ∧ d = d' then some r else none
  | ⟨.fileSize n p, r⟩, .fileSize n' p' =>
    if n = n' ∧ p = p' then some r else none
  | _, _ => none

/-! ## Complete and prefix trace semantics -/

namespace Free

/-- Complete trace-and-return semantics: `p` performs the operations of `t` in order,
each continuation receives the recorded response, and `p` then returns `a`. -/
inductive Runs : Free N α → Trace N → α → Prop where
  | pure (a : α) : Runs (.pure a) [] a
  | op {o : Op N} {k : o.Resp → Free N α} {r : o.Resp} {t : Trace N} {a : α} :
      Runs (k r) t a → Runs (.op o k) (⟨o, r⟩ :: t) a

/-- Prefix semantics: `t` is a finite observation of `p`, which may still be
running. The empty trace is a prefix trace of every program. -/
inductive Prefix : Free N α → Trace N → Prop where
  | nil (p : Free N α) : Prefix p []
  | op {o : Op N} {k : o.Resp → Free N α} {r : o.Resp} {t : Trace N} :
      Prefix (k r) t → Prefix (.op o k) (⟨o, r⟩ :: t)

/-! ## Trace sets of a program -/

/-- The complete traces after which `p` returns `a`. -/
def returning (p : Free N α) (a : α) : TraceSet N := {t | p.Runs t a}

/-- The complete traces of `p`, whatever it returns. -/
def complete (p : Free N α) : TraceSet N := {t | ∃ a, p.Runs t a}

/-- The prefix traces of `p`: everything observable of `p` after finitely many steps. -/
def prefixes (p : Free N α) : TraceSet N := {t | p.Prefix t}

/-! ## Deterministic replay interpreter -/

/-- Feed one event to a program: the residual program, if the event answers the
program's next operation. A finished program accepts no event. -/
def resume [DecidableEq N] : Free N α → Event N → Option (Free N α)
  | .pure _, _ => none
  | .op o k, e => (e.respFor? o).map k

/-- Feed a whole trace to a program: the residual program, or `none` if some event
does not answer the operation the program performs at that point. -/
def replay [DecidableEq N] (p : Free N α) : Trace N → Option (Free N α)
  | [] => some p
  | e :: t => (p.resume e).bind fun q => q.replay t

/-- The return value of a finished program. -/
def result? : Free N α → Option α
  | .pure a => some a
  | .op .. => none

/-- The return value after replaying a complete trace, if it is one. -/
def complete? [DecidableEq N] (p : Free N α) (t : Trace N) : Option α :=
  (p.replay t).bind result?

/-! ## Effect logging -/

/-- Run a program through a handler and also return the trace of performed
operations together with the responses the handler actually gave. -/
def foldTrace {m : Type → Type} [Monad m] (h : (o : Op N) → m o.Resp) :
    Free N α → m (α × Trace N)
  | .pure a => Pure.pure (a, [])
  | .op o k => h o >>= fun r => (k r).foldTrace h >>= fun x => Pure.pure (x.1, ⟨o, r⟩ :: x.2)

end Free

/-- Instrument a handler: perform the operation, then append the event to a log
kept in state. Folding with it is `Free.foldTrace` with the log appended. -/
def logHandler {m : Type → Type} [Monad m] (h : (o : Op N) → m o.Resp) :
    (o : Op N) → StateT (Trace N) m o.Resp :=
  fun o log => h o >>= fun r => Pure.pure (r, log ++ [⟨o, r⟩])

/-! ## Deterministic step handlers and replay -/

/-- A deterministic one-step semantics for the data-plane operations, in the shape of
`Silmaril.Machine.SqliteVfs.Handler`. `storeStep` is an instance. -/
abbrev StepHandler (N σ : Type) := σ → (o : Op N) → o.Resp × σ

/-- A step handler as a handler for `Free.fold` in `StateM σ`. -/
def StepHandler.toStateM (step : StepHandler N σ) (o : Op N) : StateM σ o.Resp :=
  fun s => step s o

/-- `t` is the trace `step` produces from `s`, ending in `s'`: every recorded response
is the one `step` gives in the state reached so far. -/
inductive Trace.Replays (step : StepHandler N σ) : σ → Trace N → σ → Prop where
  | nil (s : σ) : Replays step s [] s
  | cons {s s' : σ} {o : Op N} {r : o.Resp} {t : Trace N} :
      (step s o).1 = r → Replays step (step s o).2 t s' → Replays step s (⟨o, r⟩ :: t) s'

end Silmaril.Machine.SQLite.Spec.Vfs
