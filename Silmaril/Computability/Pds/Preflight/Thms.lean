module

public import Silmaril.Computability.Pds.Preflight.Defs
public import Silmaril.Computability.Pds.Clause.Thms
public import Silmaril.Computability.Pds.Pack.Thms
public import Silmaril.Computability.Pds.Raw.Defs
import Silmaril.Proofs.Computability.Pds.Preflight

/-!
# The preflight's theorems

* The validator's language is the raw one: `clLang bs = true ↔ ∃ q, rawQuery bs = some q ∧
  valid q = true` (`clLang_iff_rawQuery`).
* **Rejection is unchanged** (`preflight_reject`). For a string `rawQuery` cannot decode
  (`preflight_rawQuery_none`) or that decodes to an invalid query (`preflight_invalid`), the
  preflight halts in the validator's own rejecting configuration, after the validator's own
  number of transitions. The downstream stacks are empty and the downstream machine never runs.
* **The handover is exact** (`preflight_enter`). If the validator accepts after exactly `j`
  transitions, the preflight is at the downstream entry after exactly `j`, with the bits
  restored on the shared input stack and the echo, every counter and every downstream stack
  empty. `preflight_valid` adds the validator's bound, and `preflight_then` continues with the
  downstream machine's own runs.
* **With the packer** (`preflight_pack`): on any valid raw string, the validator and then the
  packer's four record regions run, with the counts added.

Nothing here decides reachability. The downstream machine is entered on valid queries, and what
it computes is its own business.
-/

public section

namespace Silmaril.Computability.Pds.Preflight

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Clause
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Silmaril.Computability.Pds.ListStage (Cfg.mapLabel)
open Turing

/-! ## The splice, one transition at a time -/

/-- Away from the success label, one preflight transition is one validator transition. -/
theorem step_vcfg (D : Downstream) {l : QLbl} (hl : l ≠ accLabel) (v : St)
    (S : ∀ k, List (alph k)) :
    TM2.step (preProgram D) (vcfg D ⟨some l, v, S⟩) =
      (TM2.step clProgram ⟨some l, v, S⟩).map (vcfg D) :=
  Proofs.Computability.Pds.Preflight.step_vcfg D hl v S

/-- At the success label the validator accepts and halts. -/
theorem step_acc (v : St) (S : ∀ k, List (alph k)) :
    TM2.step clProgram ⟨some accLabel, v, S⟩ = some ⟨none, .accept, S⟩ :=
  Proofs.Computability.Pds.Preflight.step_acc v S

/-- At the success label the preflight enters the downstream machine on the same stacks. -/
theorem step_splice (D : Downstream) (v : St) (S : ∀ k, List (alph k)) :
    TM2.step (preProgram D) (vcfg D ⟨some accLabel, v, S⟩) =
      some (dcfg D (extCfg (noExt D) ⟨some D.entry, .start, S⟩)) :=
  Proofs.Computability.Pds.Preflight.step_splice D v S

/-- Validator runs that do not end in the success halt carry over with the same count. -/
theorem runs_vcfg (D : Downstream) (k : Nat) (c c' : TM2.Cfg alph QLbl St)
    (h : runSteps clProgram k c = some c') (hout : ∀ S, c' ≠ ⟨none, .accept, S⟩) :
    runSteps (preProgram D) k (vcfg D c) = some (vcfg D c') :=
  Proofs.Computability.Pds.Preflight.runs_vcfg D k c c' h hout

/-- Downstream runs carry over with the same count. -/
theorem runs_dcfg (D : Downstream) (k : Nat) (c : TM2.Cfg (extAlph alph D.Δ) D.Λ St) :
    runSteps (preProgram D) k (dcfg D c) = (runSteps D.m k c).map (dcfg D) :=
  Proofs.Computability.Pds.Preflight.runs_dcfg D k c

/-- The preflight starts where the validator starts, with the downstream stacks empty. -/
theorem initList_preflight (D : Downstream) (bs : List Bool) :
    Turing.initList (preflight D) bs = vcfg D (cfg .start (.lst .states .l1) bs [] noCtr) :=
  Proofs.Computability.Pds.Preflight.initList_preflight D bs

/-! ## The validator's language, raw -/

/-- **The validator accepts exactly the raw strings that decode to a valid query.** -/
theorem clLang_iff_rawQuery (bs : List Bool) :
    clLang bs = true ↔ ∃ q, Raw.rawQuery bs = some q ∧ Checker.valid q = true :=
  Proofs.Computability.Pds.Preflight.clLang_iff_rawQuery bs

/-! ## Rejection -/

/-- **Rejection is unchanged**: the validator's rejecting halt, at the same count, within the
validator's bound, with the downstream stacks empty. -/
theorem preflight_reject (D : Downstream) (bs : List Bool) (h : clLang bs = false) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) = some c ∧
      Halted clProgram c ∧ accepts c = false ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) = some (vcfg D c) ∧
      Halted (preProgram D) (vcfg D c) :=
  Proofs.Computability.Pds.Preflight.preflight_reject D bs h

/-- **Syntax rejection**: a string `rawQuery` cannot decode. -/
theorem preflight_rawQuery_none (D : Downstream) {bs : List Bool}
    (h : Raw.rawQuery bs = none) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) = some c ∧
      Halted clProgram c ∧ accepts c = false ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) = some (vcfg D c) ∧
      Halted (preProgram D) (vcfg D c) :=
  preflight_reject D bs (Proofs.Computability.Pds.Preflight.clLang_false_of_none h)

/-- **Semantic rejection**: a string that decodes to a query failing `Checker.valid`. -/
theorem preflight_invalid (D : Downstream) {bs : List Bool} {q : Query}
    (h : Raw.rawQuery bs = some q) (hv : Checker.valid q = false) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) = some c ∧
      Halted clProgram c ∧ accepts c = false ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) = some (vcfg D c) ∧
      Halted (preProgram D) (vcfg D c) :=
  preflight_reject D bs (Proofs.Computability.Pds.Preflight.clLang_false_of_invalid h hv)

/-! ## The handover -/

/-- **Exact handover**: the validator's accepting count is the preflight's count to the
downstream entry, on the restored bits with every other stack clean. -/
theorem preflight_enter (D : Downstream) {bs : List Bool} {j : Nat}
    (h : runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) =
      some (hlt .accept bs [] noCtr)) :
    runSteps (preProgram D) j (Turing.initList (preflight D) bs) =
      some (dcfg D (entryCfg D bs)) :=
  Proofs.Computability.Pds.Preflight.preflight_enter D h

/-- On every valid raw string: the validator accepts within its bound, and the preflight is at
the downstream entry after the same number of transitions. -/
theorem preflight_valid (D : Downstream) {bs : List Bool} {q : Query}
    (h : Raw.rawQuery bs = some q) (hv : Checker.valid q = true) :
    ∃ j, j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) =
        some (hlt .accept bs [] noCtr) ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) =
        some (dcfg D (entryCfg D bs)) :=
  Proofs.Computability.Pds.Preflight.preflight_valid D ((clLang_iff_rawQuery bs).mpr ⟨q, h, hv⟩)

/-- After the handover the downstream machine runs exactly as on its own. -/
theorem preflight_then (D : Downstream) {bs : List Bool} {j k : Nat}
    {c' : TM2.Cfg (extAlph alph D.Δ) D.Λ St}
    (h : runSteps (preProgram D) j (Turing.initList (preflight D) bs) =
      some (dcfg D (entryCfg D bs)))
    (hd : runSteps D.m k (entryCfg D bs) = some c') :
    runSteps (preProgram D) (j + k) (Turing.initList (preflight D) bs) = some (dcfg D c') :=
  Proofs.Computability.Pds.Preflight.preflight_then D h hd

/-! ## The packer after the validator -/

/-- The downstream entry is the packer's own initial configuration. -/
theorem entryCfg_packDown (bs : List Bool) :
    entryCfg packDown bs = Pack.pcfg .start Pack.packEntry bs [] noCtr Pack.noRec :=
  Proofs.Computability.Pds.Preflight.entryCfg_packDown bs

/-- **Validator, then packer**, on any valid raw string: the validator's accepting count, then
the packer's exact count to the final-states field with the declaration, letter, rule and edge
records written. -/
theorem preflight_pack {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) :
    ∃ j, j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (.lst .states .l1) bs [] noCtr) =
        some (hlt .accept bs [] noCtr) ∧
      runSteps (preProgram packDown)
          (j + (Pack.packCost q.states q.letters + Pack.ruleCost (q.rules.map Pack.ruleTuple)
            + Pack.edgesCost (q.edges.map Pack.edgeTuple)))
          (Turing.initList (preflight packDown) bs) =
        some (dcfg packDown (Pack.pcfg .start (.q (.lst .final .l1))
          (tokensBits (Pack.finalTailToks q)) [] noCtr
          (Pack.recs4 q.states q.letters q.rules q.edges))) :=
  Proofs.Computability.Pds.Preflight.preflight_pack h hv

end Silmaril.Computability.Pds.Preflight

end
