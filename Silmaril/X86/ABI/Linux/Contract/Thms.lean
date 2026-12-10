module

public import Silmaril.X86.ABI.Linux.Contract
public import Silmaril.X86.ABI.Linux.Thms
import Silmaril.Proofs.X86.ABI.Linux.Contract

/-! Observation and location laws for the two Linux ABI contracts. -/

public section

namespace Silmaril.X86.ABI.Linux.Contract

theorem bare_pre_iff (s : Signature) (st : State) (k : Limits) (a : Arguments s) :
    bare.pre s st k a ↔ selector s.mode.entry st = some s ∧
      decode s (observe s.mode.entry st) = a :=
  Proofs.bare_pre_iff s st k a

theorem bare_post_iff (s : Signature) (b a : State) (k : Limits) (x : Arguments s)
    (y : ReturnValue s) :
    bare.post s b k x a y ↔ decodeReturn s (a.read .rax) = some y := Iff.rfl

theorem operand_read {s : Signature} {st : State} {k : Limits} {a : Arguments s}
    (h : bare.pre s st k a) (i : Slot) :
    (st.read (s.mode.entry.reg i)).setWidth (s.width i) = a.get i :=
  congrArg (fun v : Arguments s => v.get i) ((bare_pre_iff s st k a).mp h).2

theorem result_read {s : Signature} {b a : State} {k : Limits}
    {x : Arguments s} {y : ReturnValue s} (h : bare.post s b k x a y) :
    (a.read .rax).setWidth s.mode.regBits = y.raw := by
  have hw := encode_decodeReturn (a.read .rax) y h
  simpa [encodeReturn, regBits_le] using congrArg (BitVec.setWidth s.mode.regBits) hw.symm

/-- Every catalogued request and admissible response has a representative. -/
theorem bare_install {m : Mode} {s : Signature} (h : s ∈ catalogue m)
    (b a : State) (k : Limits) (x : Arguments s) (y : ReturnValue s) :
    bare.Holds s (install s.mode.entry (encode x) b) k x (a.write .rax (encodeReturn y)) y := by
  refine ⟨represents_install h x b, ?_⟩
  simp [bare_post_iff]

theorem forget_holds {s : Signature} {b a : MState} {k : Limits}
    {p : Precondition s} {r : Postcondition s} (h : full.Holds s b k p a r) :
    bare.Holds s b.core k p.args a.core r.result :=
  ⟨h.1.1, h.2.1⟩

/-- Lift by sampling exactly the checked memories specified by the contract.
A sample can be partial. This law does not guarantee accessibility. -/
theorem lift_holds {s : Signature} {b a : MState} {k : Limits}
    {x : Arguments s} {y : ReturnValue s} (h : bare.Holds s b.core k x a.core y) :
    full.Holds s b k (x.pre (.ofMemory b.memory .read) k) a
      (x.post y (.ofMemory b.memory .read) (.written b.memory a.memory) k) :=
  ⟨⟨h.1, rfl⟩, ⟨h.2, rfl⟩⟩

theorem full_unique {s : Signature} {b a : MState} {k : Limits}
    {p p' : Precondition s} {r r' : Postcondition s}
    (h : full.Holds s b k p a r) (h' : full.Holds s b k p' a r') :
    p = p' ∧ r = r' :=
  Proofs.full_unique h h'

theorem register_agreement {s : Signature} (k : Limits)
    (p : Precondition s) (r : Postcondition s) (phase : Phase) (q : ABI.Query Location) :
    (full.locations s k p r phase q).registers =
      (bare.locations s k p.args r.result phase q).registers := by
  cases phase <;> rfl

theorem lowBits_exact (reg : Reg) (n : Nat) (hn : n ≤ 64) :
    (lowBits reg n).complete = true ∧
    (lowBits reg n).known.map (fun r => (r.reg, r.bits.base, r.bits.size)) =
      if n = 0 then [] else [(reg, 0, n)] :=
  Proofs.lowBits_exact reg n hn

theorem operand_exact (s : Signature) (i : Slot) :
    let regs := inputRegs s ⟨.operand i, .read, .value⟩
    regs.complete = true ∧ regs.known.map (fun r => (r.reg, r.bits.base, r.bits.size)) =
      if s.width i = 0 then [] else [(s.mode.entry.reg i, 0, s.width i)] :=
  lowBits_exact _ _ ((width_le s i).trans (regBits_le s.mode))

theorem byteRanges_exact {m : Mode} (xs : List (Area m)) :
    (byteRanges xs).complete = true ∧
    (byteRanges xs).known.map (fun r => (r.base, r.size)) =
      xs.map (fun a => (a.span.base, a.span.size)) :=
  Proofs.byteRanges_exact xs

/-- No Linux area is lost to conversion, even when an unresolved sibling
prevents an exhaustive answer. -/
theorem pointee_exact {m : Mode} (tree : Linux.Footprint m) (i : Slot) (d : ABI.Direction) :
    let ranges := userObjects tree ⟨.operand i, d, .pointee⟩
    ranges.complete = tree.issues.isEmpty ∧
      ranges.known.map (fun r => (r.base, r.size)) =
        (areas tree i d).map (fun a => (a.span.base, a.span.size)) := by
  obtain ⟨valid, same⟩ := byteRanges_exact (areas tree i d)
  exact ⟨by simp [userObjects, valid], same⟩

theorem unresolved_overlap {m : Mode} {tree : Linux.Footprint m} {issue : Obligation}
    (h : issue ∈ tree.issues) (i : Slot) (d : ABI.Direction) (r : ByteRange)
    (regs : Ranges (RegRange width)) :
    (ABI.Footprint.mk regs (userObjects tree ⟨.operand i, d, .pointee⟩)).overlapsMem r ≠
      some false :=
  Proofs.unresolved_overlap h i d r regs

/-- Existentially hiding both trees and the limits leaves only the
register constraint. In particular this says nothing about a frame. -/
theorem full_step_iff (s : Signature) (b a : MState) :
    full.Step s b a ↔ bare.Step s b.core a.core :=
  Proofs.full_step_iff s b a

/-- One way to justify the stronger assumption for a modeled store. -/
theorem frame_of_writeBytes {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (complete : (logicalWrites tree).complete = true) {span : ByteRange}
    (known : span ∈ (logicalWrites tree).known) {bytes : Bytes} (fits : bytes.length ≤ span.size)
    (h : before.writeBytes span.base bytes = some after) :
    LogicalFrame tree before after :=
  Proofs.frame_of_writeBytes complete known fits h

theorem frame_byte {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (frame : LogicalFrame tree before after) {probe : ByteRange}
    (h : writeOverlap tree probe = some false) {p : Nat} (hp : probe.Contains p) :
    after.bytes.get? p = before.bytes.get? p :=
  Proofs.frame_byte frame h hp

theorem frame_readWith {m : Mode} {tree : Linux.Footprint m} {before after : Process.Memory}
    (frame : LogicalFrame tree before after) {probe : ByteRange}
    (h : writeOverlap tree probe = some false) (access : Process.Access) :
    after.readWith access probe.base probe.size = before.readWith access probe.base probe.size :=
  Proofs.frame_readWith frame h access

end Silmaril.X86.ABI.Linux.Contract
