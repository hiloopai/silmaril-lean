module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Execution.Thms
public import Silmaril.Compiler.Core.Verified.StrongSequence.Ranked.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked

open Core Core.Dynamics Core.MemoryTrace.IntSlot Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {source : Body} {raw : EE} {budget : Nat} {inventory : List SourceRow}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- Each write carries the checked operand and its range proof, with paths
relocated at each strong binder. -/
def prefixRows : {source : Body} → {raw : EE} → {budget : Nat} → {inventory : List SourceRow} →
    Spine p loc marker ci source raw budget inventory → List Row
  | _, _, _, _, .ending _ => []
  | _, _, _, _, .store _ _ value _ operand erased _ _ _ _ _ tail =>
    (⟨([0,0],.pos,.store .na),.write value (storeFits operand erased),true,rfl⟩ : Row) ::
      (prefixRows tail).map (Row.under 1)

def taken (c : Spine p loc marker ci source raw budget inventory) (old : Int) : Bool := c.last old == c.reader.compare

/-- The terminal reader's scan order, with the two arm positions retained
and relocated under the checked reader path. -/
def suffixRows (c : Spine p loc marker ci source raw budget inventory) (old : Int) : List Row :=
  let r := c.reader
  let s := c.readerChecked
  let path := c.readerPath
  [⟨(path ++ r.guardPath,.pos,.load .na),.read,true,rfl⟩,
   ⟨(path ++ r.yesPath,.neg,.store .na),.write s.yes.arm.literal s.yesFits,taken c old,rfl⟩,
   ⟨(path ++ r.noPath,.neg,.store .na),.write s.no.arm.literal s.noFits,!(taken c old),rfl⟩,
   ⟨(path ++ r.resultPath,.pos,.load .na),.read,true,rfl⟩]

structure Projection {fuel : Nat} (q : Selected p fuel) (slot : Initializer.SlotRun p.global file seed base) where

def project {fuel : Nat} (q : Selected p fuel) (slot : Initializer.SlotRun p.global file seed base) : Projection q slot := ⟨⟩

namespace Projection

variable {fuel : Nat} {q : Selected p fuel} {slot : Initializer.SlotRun p.global file seed base}

abbrev initValue (_ : Projection q slot) : Int := p.global.shape.literal

def rows (a : Projection q slot) : List Row := prefixRows q.body.spine ++ suffixRows q.body.spine a.initValue

def carrier (a : Projection q slot) : Carrier a.rows.length :=
  Silmaril.Compile.Core.Verified.StrongSequence.Ranked.carrier a.rows a.initValue slot.initialized.bounded

def fixed (a : Projection q slot) (tid : Nat) : Fixed (a.rows.length + 1) :=
  Silmaril.Compile.Core.Verified.StrongSequence.Ranked.fixed a.rows a.initValue slot.initialized.bounded tid

def path (a : Projection q slot) : Rank a.rows.length → Branch.PathRoot × CoreAdapter.Path :=
  Fin.cases (.initializer, Stage.store.path) (fun i => (.reader, (a.rows.get i).site.1))

def preRank (a : Projection q slot) (i : Fin (prefixRows q.body.spine).length) : Rank a.rows.length :=
  ⟨i+1, by simp [rows]; omega⟩

def readerRank (a : Projection q slot) (i : Fin (suffixRows q.body.spine a.initValue).length) : Rank a.rows.length :=
  ⟨(prefixRows q.body.spine).length + i + 1, by simp [rows]⟩

def prefixRanks (a : Projection q slot) : List (Rank a.rows.length) :=
  (List.finRange (prefixRows q.body.spine).length).map a.preRank

def guardRank (a : Projection q slot) : Rank a.rows.length := a.readerRank ⟨0,by simp [suffixRows]⟩
def yesRank (a : Projection q slot) : Rank a.rows.length := a.readerRank ⟨1,by simp [suffixRows]⟩
def noRank (a : Projection q slot) : Rank a.rows.length := a.readerRank ⟨2,by simp [suffixRows]⟩
def resultRank (a : Projection q slot) : Rank a.rows.length := a.readerRank ⟨3,by simp [suffixRows]⟩

def armRank (a : Projection q slot) : Rank a.rows.length := if taken q.body.spine a.initValue then a.yesRank else a.noRank

/-- One-based rank of the last prefix write; zero is the checked initializer
store when the prefix list is empty. -/
def guardSource (a : Projection q slot) : Rank a.rows.length :=
  ⟨(prefixRows q.body.spine).length,by simp [rows]⟩

end Projection
end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked
