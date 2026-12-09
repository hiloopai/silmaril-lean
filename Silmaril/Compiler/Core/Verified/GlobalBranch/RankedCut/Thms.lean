module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.RankedCut
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton WitnessSmt WitnessSmt.RankedReplay

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {u : Upstream} {es : List Emission} {p : Prepared c file seed base} {k : p.Skeleton u es} {t : Nat}

theorem sourceRow_lt_iff (a b : Rank 4) : sourceRow a < sourceRow b ↔ a < b :=
  Nat.succ_lt_succ_iff

theorem Checked.sourceShape (_q : Checked p k t) : k.shape = p.shape := shapeProof

theorem Checked.byPath (q : Checked p k t) (i : Rank 4) :
    ∃! b, b ∈ k.bindings ∧ typedPath b = path p i := pathProof q i

theorem Checked.identity (q : Checked p k t) (i : Rank 4) :
    ∃ b ∈ k.bindings, typedPath b = path p i ∧ b.2.aid = (site p i).2.id ∧
      b.2.identity.origin = opOrigin (q.operations.op i) :=
  identityProof q i

theorem Checked.rawSites (_q : Checked p k t) : sites 128 [] p.erased.body = some
    [((path p 1).2, .pos, .load .na), ((path p 2).2, .neg, .store .na),
     ((path p 3).2, .neg, .store .na), ((path p 4).2, .pos, .load .na)] := p.erased.sourceSites

theorem Checked.entrySlot (q : Checked p k t) :
    Mem.Concrete.InitializedInt.Holds p.slot.memory p.slot.id p.slot.addr q.operations.initial := p.slot.initialized

/-- The existing selected comparison supplies the attributed upstream prefix
payload when that receipt is available. The cut itself does not require one. -/
theorem Checked.attributedEntry (q : Checked p k t) {labels : Labels} {g : Projected.Execution}
    {a : Admission.Table} {ret : ReturnJoin.Slice} (comparison : Comparison p labels k.bindings g a ret)
    (old : p.old = 17) : a.valuation.rf.write.wval 1 = .int (.specified q.operations.initial) := by
  change a.valuation.rf.write.wval 1 = .int (.specified p.old)
  rw [old]
  exact comparison.prefixPayload

theorem Checked.form (q : Checked p k t) (i : Rank 4) :
    ((sourceFixed p t).event (sourceRow i)).form = formOf (q.operations.op i) := primitiveProof q i

theorem Checked.payload (q : Checked p k t) {i : Rank 4} {z : Int} {range : Mem.Concrete.IntRange z}
    (write : q.operations.op i = .write z range) : p.shape.storePayload (sourceRow i) = some z := payloadProof q write

theorem Checked.activity (q : Checked p k t) (i : Rank 4) :
    (fixed p q.operations t).active i = (sourceFixed p t).active (sourceRow i) := rfl

theorem Checked.sameLocation (q : Checked p k t) (a b : Rank 4) :
    (sourceFixed p t).sameLoc (sourceRow a) (sourceRow b) = true := slotProof q a b

theorem Checked.sourceOrder (q : Checked p k t) : renameEdges k.bindings u.po = some p.shape.preexec.po := by
  simpa only [q.sourceShape] using k.proved.po

theorem Checked.restrictedPo (q : Checked p k t) {a b : Rank 4} (za : a ≠ 0) (zb : b ≠ 0)
    (aa : (fixed p q.operations t).active a = true) (ab : (fixed p q.operations t).active b = true) :
    (sourceFixed p t).structural .po (sourceRow a) (sourceRow b) = (fixed p q.operations t).structural .po a b :=
  poProof q za zb aa ab

theorem Checked.noInitialPo (q : Checked p k t) (i : Rank 4) :
    (fixed p q.operations t).structural .po 0 i = false := rfl

def Checked.serial (q : Checked p k t) : SerialStructure q.operations (fixed p q.operations t) := serialProof q

theorem Checked.serialReadValue (q : Checked p k t) (i : Rank 4) : q.serial.readValue i = readValue p i :=
  serialReadsProof q i

theorem Checked.serialWriteValue (q : Checked p k t) (i : Rank 4) : q.serial.writeValue i = q.operations.payload i :=
  serialWritesProof q i

theorem Checked.activeRows (q : Checked p k t) :
    Carrier.rows (fixed p q.operations t) = if p.shape.body.taken p.readValues then [1,2,4] else [1,3,4] :=
  cutRows q

theorem Checked.readsAgree (q : Checked p k t) : q.serial.ReadsAgree := readsProof q

theorem Checked.satisfiable (q : Checked p k t) : (script (fixed p q.operations t)).Sat :=
  q.serial.scriptSat_iff.mpr q.readsAgree

theorem Checked.canonicalPasses (q : Checked p k t) :
    Passes (fixed p q.operations t) (canonical q.operations (fixed p q.operations t)) :=
  (⟨q.serial,q.readsAgree⟩ : Serial q.operations (fixed p q.operations t)).canonicalPasses

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut
