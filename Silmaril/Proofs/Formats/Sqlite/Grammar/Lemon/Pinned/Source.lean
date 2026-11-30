module
import all Init.Data.ByteArray.Lex
import all Init.Data.List.Lex
import all Init.Data.List.Sort.Basic
import Lean.Elab.Tactic.Cbv
import all Silmaril.Formats.Lemon.Table.Source.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Defs
import all Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Collect
meta import all Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Collect
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Read
public meta import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Eval
public meta import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Native

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned

open Silmaril.Formats.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option cbv.maxSteps 2000000

private abbrev defaultAcc := (defaultCollections.getLastD initial).2
private abbrev extendedAcc := (extendedCollections.getLastD initial).2

public meta section

open Lean Elab

-- Propose name lists so each closed check can normalize one operation at a time.
elab "pinned_names% " names:term : term => do
  let type := toTypeExpr (List String)
  let value ← Term.elabTerm names (some type)
  Term.synthesizeSyntheticMVarsNoPostponing
  let names ← unsafe Meta.evalExpr (List String) type value
  return toExpr names

end

private def defaultLhs : List String :=
  pinned_names% ((defaultGrammar.rules.toList.map (·.lhs)).eraseDups)
private def extendedLhs : List String :=
  pinned_names% ((extendedGrammar.rules.toList.map (·.lhs)).eraseDups)

private def defaultTerminalNames : List String := pinned_names% (defaultAcc.terminals.eraseDups)
private def extendedTerminalNames : List String := pinned_names% (extendedAcc.terminals.eraseDups)

private theorem defaultNames :
    defaultAcc.terminals.eraseDups = defaultTerminalNames := by replay_source_equality
private theorem extendedNames :
    extendedAcc.terminals.eraseDups = extendedTerminalNames := by replay_source_equality

private theorem defaultPrepared :
    Table.prepare defaultAcc = .ok (defaultGrammar.start, defaultLhs) := by
  replay_source_equality

private theorem extendedPrepared :
    Table.prepare extendedAcc = .ok (extendedGrammar.start, extendedLhs) := by
  replay_source_equality

private theorem defaultRules :
    defaultAcc.rules.toList.mapM
      (Table.finishRule defaultGrammar.start defaultLhs defaultAcc.priorities) =
      .ok defaultGrammar.rules.toList := by
  repeat' apply mapM_cons_ok
  all_goals replay_source_equality

private theorem extendedRules :
    extendedAcc.rules.toList.mapM
      (Table.finishRule extendedGrammar.start extendedLhs extendedAcc.priorities) =
      .ok extendedGrammar.rules.toList := by
  repeat' apply mapM_cons_ok
  all_goals replay_source_equality

private theorem defaultTerminals :
    defaultAcc.terminals.eraseDups.mergeSort = defaultGrammar.terminals := by
  rw [defaultNames]
  cbv

private theorem extendedTerminals :
    extendedAcc.terminals.eraseDups.mergeSort = extendedGrammar.terminals := by
  rw [extendedNames]
  cbv

public theorem default_source :
    (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) =
      .ok defaultGrammar := by
  rw [readJoined]
  change Table.elaborate joined defaultConfiguration = _
  unfold Table.elaborate joined
  rw [defaultCollected.result]
  change Table.finish defaultAcc = _
  unfold Table.finish
  rw [defaultPrepared]
  change (do
    let rules ← defaultAcc.rules.toList.mapM
      (Table.finishRule defaultGrammar.start defaultLhs defaultAcc.priorities)
    pure (⟨defaultGrammar.start, rules.toArray, defaultAcc.terminals.eraseDups.mergeSort,
      defaultAcc.priorities, defaultAcc.fallback, defaultAcc.wildcard⟩ : Table.Grammar)) = _
  rw [defaultRules, defaultTerminals]
  replay_source_equality

public theorem extended_source :
    (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) =
      .ok extendedGrammar := by
  rw [readJoined]
  change Table.elaborate joined extendedConfiguration = _
  unfold Table.elaborate joined
  rw [extendedCollected.result]
  change Table.finish extendedAcc = _
  unfold Table.finish
  rw [extendedPrepared]
  change (do
    let rules ← extendedAcc.rules.toList.mapM
      (Table.finishRule extendedGrammar.start extendedLhs extendedAcc.priorities)
    pure (⟨extendedGrammar.start, rules.toArray, extendedAcc.terminals.eraseDups.mergeSort,
      extendedAcc.priorities, extendedAcc.fallback, extendedAcc.wildcard⟩ : Table.Grammar)) = _
  rw [extendedRules, extendedTerminals]
  replay_source_equality

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned
