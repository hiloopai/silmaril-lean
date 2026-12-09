module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainRanked
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection

open Core Core.Dynamics Core.MemoryTrace.IntSlot Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row activity)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {fuel : Nat} {q : Selected p fuel} {slot : Initializer.SlotRun p.global file seed base}

/-- The static rank inventory is the exact scan order, including both arms. -/
theorem sites (a : Projection q slot) : a.rows.map Row.site = q.body.rows := scanProof a

theorem typedScan (a : Projection q slot) : TypedBranch.sites q.body.budget [] q.source = some (a.rows.map Row.site) :=
  a.sites.symm ▸ q.body.spine.typedScan

theorem erasedScan (a : Projection q slot) : TypedBranch.sites q.body.budget [] q.body.raw = some (a.rows.map Row.site) :=
  a.sites.symm ▸ q.body.spine.erasedScan

theorem uniquePaths (a : Projection q slot) : ((a.rows.map Row.site).map Prod.fst).Nodup :=
  a.sites.symm ▸ q.unique

theorem initializerOccurrence (a : Projection q slot) : CoreVariadic.occurrences [] p.global.shape.body =
    [(Stage.create.path,p.global.shape.createAction),((a.path 0).2,p.global.shape.storeAction)] :=
  p.global.shape.occurrences

theorem entrySlot (a : Projection q slot) :
    Mem.Concrete.InitializedInt.Holds slot.memory slot.id slot.addr a.carrier.initial := slot.initialized

theorem prefixLength (a : Projection q slot) : a.prefixRanks.length = q.body.spine.stores.length := by
  simpa only [Projection.prefixRanks,List.length_map,List.length_finRange] using prefixLengthProof q.body.spine

theorem prefixOperands (_ : Projection q slot) (old : Int) :
    (prefixRows q.body.spine).map (fun r => (r.site.1,r.op.next old)) = q.body.spine.stores :=
  prefixOperandsProof q.body.spine old

theorem prefixOp (a : Projection q slot) (i : Fin (prefixRows q.body.spine).length) :
    a.carrier.op (a.preRank i) = ((prefixRows q.body.spine).get i).op := prefixOpProof a i

theorem prefixPaths (a : Projection q slot) :
    a.prefixRanks.map (fun r => (a.path r).2) = (prefixRows q.body.spine).map (fun r => r.site.1) := prefixPathsProof a

theorem activitySplit (a : Projection q slot) (tid : Nat) :
    (∀ r ∈ a.prefixRanks, (a.fixed tid).active r = true) ∧
    (a.fixed tid).active a.guardRank = true ∧ (a.fixed tid).active a.yesRank = taken q.body.spine a.initValue ∧
    (a.fixed tid).active a.noRank = !taken q.body.spine a.initValue ∧ (a.fixed tid).active a.resultRank = true :=
  activitySplitProof a tid

theorem readerPaths (a : Projection q slot) :
    a.path a.guardRank = (.reader,q.body.spine.readerPath ++ q.body.spine.reader.guardPath) ∧
    a.path a.yesRank = (.reader,q.body.spine.readerPath ++ q.body.spine.reader.yesPath) ∧
    a.path a.noRank = (.reader,q.body.spine.readerPath ++ q.body.spine.reader.noPath) ∧
    a.path a.resultRank = (.reader,q.body.spine.readerPath ++ q.body.spine.reader.resultPath) :=
  ⟨readerPathProof a _,readerPathProof a _,readerPathProof a _,readerPathProof a _⟩

theorem prefixReader (a : Projection q slot) (r : Rank a.rows.length) (hr : r ∈ a.prefixRanks) :
    (a.path r).1 = .reader := prefixReaderProof a r hr

theorem prefixOps (a : Projection q slot) :
    a.prefixRanks.map a.carrier.op = (prefixRows q.body.spine).map Row.op := prefixOpsProof a

theorem prefixWrite (a : Projection q slot) (r : Rank a.rows.length) (h : r ∈ a.prefixRanks) :
    (kindOf (a.carrier.op r)).isWrite = true := prefixWritesProof a r h

theorem guardOp (a : Projection q slot) : a.carrier.op a.guardRank = .read := guardOpProof a

theorem resultOp (a : Projection q slot) : a.carrier.op a.resultRank = .read := resultOpProof a

theorem armFits (a : Projection q slot) : Mem.Concrete.IntRange (q.body.spine.result a.initValue) := armFitsProof a

theorem armOp (a : Projection q slot) :
    a.carrier.op a.armRank = .write (q.body.spine.result a.initValue) a.armFits := armOpProof a

theorem staticRanks (a : Projection q slot) :
    (List.finRange a.rows.length).map Fin.succ = a.prefixRanks ++ [a.guardRank,a.yesRank,a.noRank,a.resultRank] :=
  staticRanksProof a

theorem activeRows (a : Projection q slot) (tid : Nat) :
    Carrier.rows (a.fixed tid) = a.prefixRanks ++ [a.guardRank,a.armRank,a.resultRank] := activeProof a tid

theorem guardSource_eq (a : Projection q slot) : a.guardSource = a.prefixRanks.getLast?.getD 0 :=
  (guardLastProof a).symm

theorem readValues (a : Projection q slot) (tid : Nat) :
    prefixValue a.carrier (a.fixed tid) a.guardRank = q.body.spine.last a.initValue ∧
      prefixValue a.carrier (a.fixed tid) a.resultRank = q.body.spine.result a.initValue := valuesProof a tid

theorem finalSlotValue (a : Projection q slot) (tid : Nat) :
    finalValue a.carrier.initial (a.carrier.ops (a.fixed tid)) = q.body.spine.result a.initValue := finalValueProof a tid

theorem labels (a : Projection q slot) (tid : Nat) : (a.carrier.ops (a.fixed tid)).map Op.label =
    List.replicate q.body.spine.stores.length "Store" ++ ["Load","Store","Load"] := labelsProof a tid

noncomputable def serial (a : Projection q slot) (tid : Nat) : Serial a.carrier (a.fixed tid) :=
  synthesized a.carrier (activity a.rows) tid rfl

theorem readValue (a : Projection q slot) (tid : Nat) (r : Rank a.rows.length) :
    (a.serial tid).readValue r = prefixValue a.carrier (a.fixed tid) r :=
  synthesized_readValue a.carrier (activity a.rows) tid rfl r

theorem writeValue (a : Projection q slot) (tid : Nat) (r : Rank a.rows.length) :
    (a.serial tid).writeValue r = a.carrier.payload r :=
  synthesized_writeValue a.carrier (activity a.rows) tid rfl r

theorem canonicalPasses (a : Projection q slot) (tid : Nat) :
    Passes (a.fixed tid) (canonical a.carrier (a.fixed tid)) := (a.serial tid).canonicalPasses

theorem localHolds (a : Projection q slot) (tid : Nat) :
    (script (a.fixed tid)).Holds (encode (canonical a.carrier (a.fixed tid))) := (a.serial tid).canonicalHolds

theorem localSat (a : Projection q slot) (tid : Nat) : (script (a.fixed tid)).Sat := (a.serial tid).canonicalSat

/-- Only the selectors of the two active reads are fixed. In particular this
places no extra condition on choices for inactive rows or on the clocks. -/
theorem readSources (a : Projection q slot) {tid : Nat} {w : Choices (a.rows.length+1)} (pass : Passes (a.fixed tid) w) :
    w.rf a.guardRank = a.guardSource ∧ w.rf a.resultRank = a.armRank := rfProof a pass

theorem readSources_of_script (a : Projection q slot) {tid : Nat} {ρ : Silmaril.Logic.Smt.Model}
    (h : (script (a.fixed tid)).Holds ρ) :
    ∃ w : Choices (a.rows.length+1), Represents ρ w ∧ Passes (a.fixed tid) w ∧
      w.rf a.guardRank = a.guardSource ∧ w.rf a.resultRank = a.armRank := by
  obtain ⟨hr,repr,pass⟩ := decode_of_holds h
  exact ⟨WitnessSmt.decode ρ hr,repr,pass,a.readSources pass⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection
