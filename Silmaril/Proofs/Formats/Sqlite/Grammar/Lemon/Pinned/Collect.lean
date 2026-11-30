module
import all Init.Data.ByteArray.Lex
import all Init.Data.List.Lex
import all Init.Data.List.Sort.Basic
import all Silmaril.Formats.Lemon.Table.Source.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read
public meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read
public meta import Lean.Elab.Deriving.ToExpr
public meta import Lean.Elab.Term
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Silmaril.Formats.Lemon.Reader.Defs
meta import all Silmaril.Formats.Lemon.Table.Source.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Defs
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Input

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned

open Silmaril.Formats.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

private abbrev initial : Table.Collection := (0, {})

public meta section

open Lean Elab

deriving instance Lean.ToExpr for Table.RuleId
deriving instance Lean.ToExpr for Table.Slot
deriving instance Lean.ToExpr for Table.Priority
deriving instance Lean.ToExpr for Table.Production
deriving instance Lean.ToExpr for Table.Elaboration

private meta def proposeCollections (defines : Configuration) : Except String (List Table.Collection) := do
  let mut state : Table.Collection := (0, {})
  let mut states := []
  for chunk in sourceChunks do
    let ast ← Source.read chunk
    state ← Table.collect defines state ast.items
    states := state :: states
  return states.reverse

elab "pinned_collections " profile:ident : term => do
  let defines ← match profile.getId with
    | `default => pure defaultConfiguration
    | `extended => pure extendedConfiguration
    | _ => throwError "expected default or extended"
  match proposeCollections defines with
  | .error msg => throwError m!"{msg}"
  | .ok states => return Lean.toExpr states

end

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private inductive Collected (defines : Configuration) :
    Table.Collection → List Source → List Table.Collection → Prop where
  | nil {state : Table.Collection} : Collected defines state [] []
  | cons {state next : Table.Collection} {ast : Source} {asts : List Source}
      {states : List Table.Collection} :
      Table.collect defines state ast.items = .ok next →
      Collected defines next asts states →
      Collected defines state (ast :: asts) (next :: states)

private theorem Collected.result {defines : Configuration} {state : Table.Collection}
    {asts : List Source} {states : List Table.Collection}
    (checked : Collected defines state asts states) :
    Table.collect defines state (asts.flatMap (·.items)) = .ok (states.getLastD state) := by
  induction checked with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.flatMap_cons, List.getLastD_cons, Table.collect, List.foldlM_append] at *
    rw [head]
    exact ih

private def defaultCollections : List Table.Collection := pinned_collections default
private def extendedCollections : List Table.Collection := pinned_collections extended

private theorem defaultCollected : Collected defaultConfiguration initial asts defaultCollections := by
  unfold asts defaultCollections
  repeat' apply Collected.cons
  all_goals first | exact Collected.nil | replay_source_equality

private theorem extendedCollected : Collected extendedConfiguration initial asts extendedCollections := by
  unfold asts extendedCollections
  repeat' apply Collected.cons
  all_goals first | exact Collected.nil | replay_source_equality

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned
