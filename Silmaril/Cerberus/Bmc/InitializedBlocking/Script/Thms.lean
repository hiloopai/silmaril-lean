module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Defs
public import Silmaril.Cerberus.Bmc.InitializedReport.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking.Script.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking

open Silmaril.Logic.Smt
open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- The decoded blocker has Boolean sort in exactly the emitted context.
This is syntactic; neither the old model nor the script must satisfy anything. -/
theorem decodeClause_sort (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool)
    (s : Script) (term : Term) (hs : script c v flags = some s) (hb : decodeClause c flags v old hr display = some term) :
    blockerSort s.decls term = some .bool :=
  Proofs.Cerberus.Bmc.InitializedBlocking.Script.decodeClause_sort c flags v old hr display s term hs hb

/-- Every emitted script accepts the checked insertion for a decoded choice. -/
theorem append_isSome (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s : Script)
    (hs : script c v flags = some s) : (append c flags v old hr display).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedBlocking.Script.append_isSome c flags v old hr display s hs

/-- Exactly one assertion is inserted just before `check-sat`. The original
commands and declaration context are untouched. -/
theorem append_layout (c : Projection p env t) (flags : Flags p) (v : σ) (old : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') :
    ∃ b, decodeClause c flags v old hr display = some b ∧ blockerSort s.decls b = some .bool ∧
      s'.decls = s.decls ∧ s'.asserts = s.asserts ++ [b] ∧
        s'.cmds = s.cmds.dropLast ++ [.assert b, .checkSat] ∧ s'.wellFormed = true :=
  Proofs.Cerberus.Bmc.InitializedBlocking.Script.append_layout c flags v old hr display s s' hs ha

/-- A second model must still satisfy the original script and, at its same
checked location and valuation, lose an old positive blocking observation. -/
theorem append_holds_iff (c : Projection p env t) (flags : Flags p) (v : σ) (old next : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') :
    s'.Holds next ↔ s.Holds next ∧ ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ hn : @WitnessSmt.InRange (ids p.metadata.preexec).length next,
        ¬ Retains (fixedFootprint c flags v loc (WitnessSmt.decode old hr) display)
          (fixedFootprint c flags v loc (WitnessSmt.decode next hn) display) :=
  Proofs.Cerberus.Bmc.InitializedBlocking.Script.append_holds_iff c flags v old next hr display s s' hs ha

/-- Survivors use the unchanged typed extraction on the second model. -/
theorem extract_survivor (c : Projection p env t) (flags : Flags p) (v : σ) (old next : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') (hm : s'.Holds next) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hn : @WitnessSmt.InRange (ids p.metadata.preexec).length next)
        (view : GenericExtraction.ExecutionView) (rows : List InitializedReport.Row),
        let w := WitnessSmt.decode next hn
        let values := ScalarRfScript.decodeValues _ next
        ¬ Retains (fixedFootprint c flags v loc (WitnessSmt.decode old hr) display)
          (fixedFootprint c flags v loc w display) ∧
        GenericExtraction.extract p.metadata.preexec v
          ((p.decodedMetadata v (observations c flags) loc values).candidate w) display = .ok (.execution view) ∧
        InitializedReport.decodeRows c flags v next hn display = some rows ∧
          rows.map InitializedReport.Row.erase = view.preexec.actions :=
  Proofs.Cerberus.Bmc.InitializedBlocking.Script.extract_survivor c flags v old next hr display s s' hs ha hm

end Silmaril.Cerberus.Bmc.InitializedBlocking
