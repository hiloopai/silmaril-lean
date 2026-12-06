module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Replay.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton Guard WitnessSmt WitnessSmt.RankedReplay MemoryTrace.IntSlot
open Silmaril.Compile.Core.Verified.ConvInt (IsInt)

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {u : Upstream} {es : List Emission} {p : Prepared c file seed base} {k : p.Skeleton u es} {t : Nat}

private theorem takeEq : p.shape.body.taken p.readValues = (p.old == c.reader.compare) := rfl

private theorem armValue : (p.arms (p.old == c.reader.compare)).arm.literal = p.value :=
  (p.arms (p.old == c.reader.compare)).literal

private theorem valueFits (q : Checked p k t) : IsInt p.value := by
  unfold Prepared.value
  split
  · exact q.yes
  · exact q.no

private theorem armOp (q : Checked p k t) :
    q.operations.op (if p.old == c.reader.compare then 2 else 3) = .write p.value (valueFits q) := by
  cases h : (p.old == c.reader.compare) <;> simp only [Prepared.value, h, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem readerLinksProof (q : Checked p k t) (labels : Labels) : ∃ m, ReaderLinks q labels m := by
  obtain ⟨guardMem,readGuard,held⟩ := p.guard.linkArm file labels base q.entrySlot p.admitted.2.2.2.1 p.integerRuntime
  let a := p.arms (p.old == c.reader.compare)
  have fits : IsInt a.arm.literal := armValue.symm ▸ valueFits q
  obtain ⟨written,held',write⟩ := a.linkStore file labels base held fits p.loadedRuntime
  have writtenSlot : Mem.Concrete.InitializedInt.Holds written p.slot.id p.slot.addr p.value := armValue ▸ held'
  obtain ⟨final,readReturn,finalHeld⟩ := p.result.linkReturn p.arms file labels base writtenSlot (valueFits q) p.loadedRuntime
  have eqOp : Op.write a.arm.literal fits = q.operations.op (if p.old == c.reader.compare then 2 else 3) := by
    rw [armOp q]
    have eq : (⟨a.arm.literal,fits⟩ : Subtype IsInt) = ⟨p.value,valueFits q⟩ := Subtype.ext (armValue (p := p))
    exact congrArg (fun (z : Subtype IsInt) => Op.write z.val z.property) eq
  have rowPlan : RoutedSegmentPlan q.operations file labels p.slot.id p.slot.addr (readerEntry p) q.operations.initial
      [1,(if p.old == c.reader.compare then 2 else 3),4] (returnReady p.value final) := by
    refine .cons q.entrySlot readGuard (.cons held (eqOp ▸ write) ?_)
    rw [armOp q]
    exact .cons writtenSlot readReturn (.nil finalHeld)
  refine ⟨final,?_⟩
  unfold ReaderLinks
  rw [q.activeRows, takeEq]
  cases h : (p.old == c.reader.compare) <;> simpa [h] using rowPlan

private theorem observations (q : Checked p k t) : q.serial.reads = [(1,p.old),(4,p.value)] := by
  unfold Linked.reads
  rw [q.activeRows, takeEq]
  cases (p.old == c.reader.compare) <;> simp only [Bool.false_eq_true,ite_false,ite_true,q.serialReadValue] <;> rfl

private theorem finalWrite (q : Checked p k t) :
    q.serial.writeValue (q.operations.source (Carrier.rows (fixed p q.operations t))) = p.value := by
  rw [q.serialWriteValue, q.activeRows, takeEq]
  cases h : (p.old == c.reader.compare) <;> simp only [Prepared.value,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem labelsEq (q : Checked p k t) :
    (q.operations.ops (fixed p q.operations t)).map Op.label = ["Load","Store","Load"] := by
  unfold Carrier.ops
  rw [q.activeRows]
  cases p.shape.body.taken p.readValues <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem completeProof (q : Checked p k t) (labels : Labels)
    (replay : ∀ m, ReaderLinks q labels m → RoutedAgreement q.serial.toLinked file labels p.slot.id p.slot.addr
      (readerEntry p) (returnReady p.value m)) : ∃ m, Completed q labels m := by
  obtain ⟨m,links⟩ := readerLinksProof q labels
  obtain ⟨observed,path,held⟩ := replay m links
  change RoutedReplay file labels p.slot.id p.slot.addr (readerEntry p) q.operations.initial
    (q.operations.ops (fixed p q.operations t)) (q.serial.reads.map Prod.snd) (returnReady p.value m)
    (q.serial.writeValue (q.operations.source (Carrier.rows (fixed p q.operations t)))) at observed
  change Mem.Concrete.InitializedInt.Holds m p.slot.id p.slot.addr
    (q.serial.writeValue (q.operations.source (Carrier.rows (fixed p q.operations t)))) at held
  rw [finalWrite q] at observed held
  rw [labelsEq q] at path
  exact ⟨m,observations q,observed,MemoryTrace.Run.trans path (returnTerminal file labels p.value m),held⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut
