module

public import Silmaril.Wasm.Component.Reference.DirectLift.Defs

/-! # Repeated direct lifts on one mutable Core store -/

@[expose] public section
namespace Silmaril.Wasm.Component.Reference.DirectLift.Session

open Engine Component.Runtime Execution.Core Game SingleThreaded
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH liftedFt)
open Numerics (Profile)

/-- Correlate a named component call with a typed Core invocation.
`Bound` checks the association against the actual export and lift tables. -/
structure Query (I : ScalarInstance) where
  export_ : SimpleExport
  args : List Component.Val
  question : I.F.Op
  slot : Nat

abbrev Named := String × List Reference.Val

def Query.named {I : ScalarInstance} (q : Query I) : Named :=
  (q.export_.name, q.args.map toRefVal)

/-- The store-independent part of the interface. A well-formed *current*
store suffices for the ABI. `Bound.ofBoundary` constructs this from one boundary. -/
structure Bound {P : Profile} {I : ScalarInstance} (funcs : List (CFuncInst (core3P P)))
    (exports : List (String × FuncId)) (q : Query I) : Prop where
  lookup : exports.lookup q.export_.name = some ⟨q.slot⟩
  lifted : funcs[q.slot]? = some (.lifted (I.addr q.question.1) (liftedFt q.export_) {} ⟨0⟩)
  abi : ∀ shared, I.WellFormed (Store.mapH (fun _ => 0) shared) →
    Boundary (P := P) I shared q.export_ q.args q.question

/-- Only host-code tags change representation. Memories, tables, globals
and the Wasm function bodies remain in the same shared store. -/
def storeOf {P : Profile} (cfg : Machine.Config (core3P P) Unit) : Store Nat :=
  Store.mapH (fun _ => 0) cfg.core

/-- Look up the name and issue a stock call without changing the configuration. -/
def namedCall (P : Profile) (prof : ProfileKind) (exports : List (String × FuncId))
    (cfg : Machine.Config (core3P P) Unit) (k : Nat) (q : Named)
    (final : Machine.Config (core3P P) Unit) (out : CallOutcome) : Prop :=
  ∃ f, exports.lookup q.1 = some f ∧
    Calls prof (refHost P).hr (refHost P).dispatch cfg ⟨k⟩ f q.2 final out

/-- Host-free operational semantics with the ABI observation at the boundary.
Core has no component call ids. -/
def coreCall (P : Profile) (I : ScalarInstance) (s : Store Nat) (_k : Nat) (q : Query I)
    (t : Store Nat) (out : CallOutcome) : Prop :=
  ∃ final r, Entry.Finishes P Det.noHost (invoke s (I.addr q.question.1) q.question.2.val) final r ∧
    Reports q.export_ out r ∧ t = final.store

/-- A finite sequence of *issued* calls. All normal returns continue,
including error values. A trap is the last issued call. The final state
is the actual post-call state, even on a trap. -/
inductive Run {S Q : Type} (call : S → Nat → Q → S → CallOutcome → Prop) :
    S → Nat → List Q → S → List CallOutcome → Prop where
  | nil (s k) : Run call s k [] s []
  | ret {s t u k q qs vs outs} (first : call s k q t (.resolved (some vs)))
      (rest : Run call t (k + 1) qs u outs) :
      Run call s k (q :: qs) u (.resolved (some vs) :: outs)
  | trap {s t k q} (first : call s k q t .trap) : Run call s k [q] t [.trap]

end Silmaril.Wasm.Component.Reference.DirectLift.Session
