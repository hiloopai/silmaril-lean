module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Defs
public import Silmaril.Compiler.Core.Verified.StrongSequence.Ranked.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Core.MemoryTrace.IntSlot Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence (parentRows)
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row join)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- The prefix value is supplied by the exact typed store checker. -/
def left (q : Selected p) (fits : Mem.Concrete.IntRange q.value) : List Row :=
  [⟨([0],.pos,.store .na),.write q.value fits,true,rfl⟩]

/-- The order is the checked child scan order, not a search by action form.
In particular the two stores have distinct paths and keep both positions. -/
def right (s : CheckedSuffix q) : List Row :=
  [⟨(q.suffix.guardPath,.pos,.load .na),.read,true,rfl⟩,
   ⟨(q.suffix.yesPath,.neg,.store .na),.write s.yes.arm.literal s.yesFits,q.taken,rfl⟩,
   ⟨(q.suffix.noPath,.neg,.store .na),.write s.no.arm.literal s.noFits,!q.taken,rfl⟩,
   ⟨(q.suffix.resultPath,.pos,.load .na),.read,true,rfl⟩]

structure Projection (s : CheckedSuffix q) (slot : Initializer.SlotRun p.global file seed base) : Type where
  prefixFits : Mem.Concrete.IntRange q.value
  prefixSites : (left q prefixFits).map Row.site = q.node.leftRows
  suffixSites : (right s).map Row.site = q.node.rightRows

def Projection.rows {s : CheckedSuffix q} {slot : Initializer.SlotRun p.global file seed base}
    (a : Projection s slot) : List Row := join (left q a.prefixFits) (right s)

def Projection.carrier {s : CheckedSuffix q} {slot : Initializer.SlotRun p.global file seed base}
    (a : Projection s slot) : Carrier a.rows.length :=
  Silmaril.Compile.Core.Verified.StrongSequence.Ranked.carrier a.rows p.global.shape.literal slot.initialized.bounded

def Projection.fixed {s : CheckedSuffix q} {slot : Initializer.SlotRun p.global file seed base}
    (a : Projection s slot) (tid : Nat) : Fixed (a.rows.length + 1) :=
  Silmaril.Compile.Core.Verified.StrongSequence.Ranked.fixed a.rows a.carrier.initial a.carrier.fits tid

/-- The initializer identity comes from its checked source shape. Rank zero
is its specified store, not the preceding allocation. -/
def Projection.path {s : CheckedSuffix q} {slot : Initializer.SlotRun p.global file seed base}
    (a : Projection s slot) : Rank a.rows.length → Branch.PathRoot × CoreAdapter.Path :=
  Fin.cases (.initializer, Stage.store.path) (fun i => (.reader, (a.rows.get i).site.1))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked
