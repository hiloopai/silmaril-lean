module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoDictionary
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator (Result build build_related)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write
open Silmaril.Languages.Starlark.Functions (Program)
open Silmaril.Languages.Starlark.Functions.Lowering (denoteExpr)

private theorem guard_open (state : State) (address : Address) (frozen : Bool) :
    (guardView state address frozen).rejection = none ↔ frozen = false ∧ address ∉ state.iterators := by
  rw [Guards.allowed_iff]
  cases frozen <;> simp [guardView]

private theorem guard_blocked (state : State) (address : Address) (cell : Cell) (key value : Value)
    (live : state.heap[address]? = some cell) (reason : Guards.Rejection)
    (blocked : (guardView state address cell.frozen).rejection = some reason) :
    writeDict address key value state = .error (reason.canonicalError address) state := by
  cases frozen : cell.frozen with
  | true =>
    have same : reason = .frozen := by simpa [guardView, Guards.Table.rejection, frozen] using blocked.symm
    subst reason
    simp [writeDict, editCell, getCell, live, frozen, bind, EStateM.bind, Guards.Rejection.canonicalError]
  | false =>
    by_cases active : address ∈ state.iterators
    · have same : reason = .activeIteration := by
        simpa [guardView, Guards.Table.rejection, frozen, active] using blocked.symm
      subst reason
      simp [writeDict, editCell, getCell, live, frozen, active, bind, EStateM.bind,
        Guards.Rejection.canonicalError]
    · simp [guardView, Guards.Table.rejection, frozen, active] at blocked

private theorem project_rows (heap : Heap) (seed : TextHash.Seed) (profile : Abstraction.KeyProfile)
    (table : Deletion.Table) (rows : List Entry)
    (related : Abstraction.Related heap profile table rows (some seed)) :
    table.entries.mapM (Abstraction.observeRow profile) = some rows := by
  have observed := Abstraction.related_rows heap profile table rows related
  have restore := congrArg (fun xs : List (Option Entry) => xs.mapM id) observed
  rw [List.mapM_map, List.mapM_map] at restore
  change table.entries.mapM (Abstraction.observeRow profile) = rows.mapM some at restore
  have pureRows := List.mapM_pure (m := Option) (f := id) (l := rows)
  rw [List.map_id] at pureRows
  exact restore.trans pureRows

theorem atAddress_admitted (seed : TextHash.Seed) (state : State) (address : Address)
    (entries : List Entry) (key value : Value) (table : Deletion.Table) (query : Abstraction.KeyObservation)
    (live : state.heap[address]? = some ⟨.dict entries, false⟩)
    (inactive : address ∉ state.iterators)
    (admitted : Abstraction.Tuple.profileWith state.heap (some seed) key = some query)
    (built : build state.heap seed entries = some table) :
    let rows := putEntry ⟨key, query.code, value⟩ entries
    let after := { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ }
    atAddress seed address key value state = .ok () after ∧
      writeDict address key value state = .ok () after := by
  let profile := Abstraction.Tuple.profileWith state.heap (some seed)
  let guarded : Guards.Table := { guardView state address false with contents := some table }
  have laws : Abstraction.Coherent state.heap profile (some seed) :=
    Abstraction.Tuple.coherent_of_stable _ _ (Abstraction.Tuple.stable_refl _)
  have encoded : state.keyOf key = .ok query.code := by
    have code := laws.canonical key query admitted
    cases key <;> exact code
  obtain ⟨next, setPhysical, canonical, related⟩ := Abstraction.writeDict_agrees
    state address profile table entries key value query laws (build_related state.heap seed entries table built)
      admitted live inactive
  refine ⟨?_, canonical⟩
  have preserved := Abstraction.Tuple.coherent_of_stable (seed := some seed) state.heap _
    (Abstraction.Tuple.stable_dictionary_edit state.heap address entries
      (putEntry ⟨key, query.code, value⟩ entries) false false live)
  have projected := project_rows _ seed profile next _ (related preserved)
  have openGuard : guarded.rejection = none := by
    simp [guarded, guardView, Guards.Table.rejection, inactive]
  have ran := Guards.set_ready (seed := some seed) state.heap guarded key value next openGuard
    setPhysical
  have viewOpen : (guardView state address false).rejection = none :=
    (guard_open state address false).mpr ⟨rfl, inactive⟩
  dsimp only [profile] at projected
  simp [atAddress, live, viewOpen, encoded, admitted, built, guarded, ran, install, Guards.Table.rows, projected]

theorem atAddress_refines (seed : TextHash.Seed) (state : State) (address : Address)
    (key value : Value) (out : Outcome Unit)
    (observed : (atAddress seed address key value state).toCanonical = some out) :
    writeDict address key value state = out := by
  cases read : state.heap[address]? with
  | none =>
    rw [Guards.writeDict_dangling state address key value read]
    simpa only [atAddress, read, Result.toCanonical, Option.some.injEq] using observed
  | some cell =>
    cases rejected : (guardView state address cell.frozen).rejection with
    | some reason =>
      rw [guard_blocked state address cell key value read reason rejected]
      simpa only [atAddress, read, rejected, Result.toCanonical, Option.some.injEq] using observed
    | none =>
      obtain ⟨mutable, inactive⟩ := (guard_open state address cell.frozen).mp rejected
      rcases cell with ⟨contents, frozen⟩
      change frozen = false at mutable
      subst frozen
      cases contents <;>
        try (simpa [atAddress, read, rejected, Result.toCanonical, writeDict, editCell, getCell,
          inactive, bind, EStateM.bind] using observed)
      case dict entries =>
        cases encoded : state.keyOf key with
        | error error =>
          have canonical : writeDict address key value state = .error error state := by
            simp [writeDict, editCell, getCell, read, inactive, encoded, bind, EStateM.bind, Except.bind]
          rw [canonical]
          simpa only [atAddress, read, rejected, encoded, Result.toCanonical, Option.some.injEq] using observed
        | ok code =>
          cases admitted : Abstraction.Tuple.profileWith state.heap (some seed) key with
          | none => simp [atAddress, read, rejected, encoded, admitted, Result.toCanonical] at observed
          | some query =>
            cases built : build state.heap seed entries with
            | none => simp [atAddress, read, rejected, encoded, admitted, built, Result.toCanonical] at observed
            | some table =>
              obtain ⟨checked, canonical⟩ := atAddress_admitted seed state address entries key value table
                query read inactive admitted built
              rw [canonical]
              simpa only [checked, Result.toCanonical, Option.some.injEq] using observed

theorem apply_refines (seed : TextHash.Seed) (state : State) (receiver key value : Value)
    (out : Outcome Unit) (observed : (apply seed receiver key value state).toCanonical = some out) :
    writePlainIndex receiver key value state = out := by
  cases receiver <;>
    first
    | exact atAddress_refines seed state _ key value out observed
    | exact Option.some.inj observed
    | cases observed

theorem eval_refines (program : Program) (seed : TextHash.Seed)
    (receiver subscript rhs : Languages.Starlark.Functions.Lowering.Expr) (state : State) (out : Outcome Unit)
    (observed : (eval program seed receiver subscript rhs state).toCanonical = some out) :
    let run := denoteExpr program (List.range program.size)
    Outcome.resume (run rhs state) (fun value afterRhs =>
      Outcome.resume (run receiver afterRhs) (fun target afterReceiver =>
        Outcome.resume (run subscript afterReceiver) (fun key => writePlainIndex target key value))) = out := by
  dsimp only
  unfold eval at observed
  cases right : denoteExpr program (List.range program.size) rhs state with
  | error error next =>
    simpa only [right, Outcome.resume, Result.toCanonical, Option.some.injEq] using observed
  | ok value afterRhs =>
    cases target : denoteExpr program (List.range program.size) receiver afterRhs with
    | error error next =>
      simpa only [right, target, Outcome.resume, Result.toCanonical, Option.some.injEq] using observed
    | ok receiverValue afterReceiver =>
      cases sub : denoteExpr program (List.range program.size) subscript afterReceiver with
      | error error next =>
        simpa only [right, target, sub, Outcome.resume, Result.toCanonical, Option.some.injEq] using observed
      | ok key reached =>
        simp only [right, target, sub, Outcome.resume] at observed ⊢
        exact apply_refines seed reached receiverValue key value out observed

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write
