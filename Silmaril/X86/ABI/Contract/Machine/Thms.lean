module

public import Silmaril.X86.ABI.Contract.Machine.Defs
import Silmaril.Proofs.X86.ABI.Contract.Machine.Laws

/-! # ABI byte observations, frames and simulations -/

public section

namespace Silmaril.X86.ABI

open Silmaril.Process (Memory)
open Silmaril.Machine.RegisterFragment (Sim Relator)

theorem RegRange.read_gpr (r : Reg) (s : State) : (gpr r).read s = s.read r := by
  simp [read, extract, gpr, gprWidth]

namespace ByteRange

@[simp] theorem toSpec_noWrap (s : ByteRange) : s.toSpec.NoWrap := s.valid.2

@[simp] theorem toSpec_covers (s : ByteRange) (i : Nat) :
    s.toSpec.Covers i ↔ s.Contains i :=
  Spec.Range.covers_iff_of_noWrap s.toSpec_noWrap i

theorem separate_iff (s t : ByteRange) :
    Spec.Separate s.toSpec t.toSpec ↔ ¬ s.Overlaps t := by
  simp [Spec.Separate, Span.overlaps_iff]

@[simp] theorem ofSpec?_isSome (r : Spec.Range) : (ofSpec? r).isSome ↔ r.NoWrap := by
  simp [ofSpec?, mk?, r.base.isLt, Spec.Range.NoWrap]

@[simp] theorem ofSpec?_toSpec (s : ByteRange) : ofSpec? s.toSpec = some s :=
  Span.mk?_self s

theorem permitted_iff (s : ByteRange) (m : Memory) (access : Process.Access) :
    m.Permitted access s.base s.size ↔ ∀ j < s.size, m.permits access (s.base + j) = true := by
  simp [Memory.Permitted, Process.addressLimit, s.valid.1, s.valid.2]

end ByteRange

theorem Ranges.Refines.mayCover {fine coarse : Ranges ByteRange}
    (h : fine.Refines coarse) (i : Nat) : fine.MayCover i → coarse.MayCover i :=
  Proofs.X86.ABI.Contract.Machine.mayCover h i

/-- A definite miss on a write bound preserves an unrelated read, including faults. -/
theorem Footprint.readBytes_eq {R : Type} {width : R → Nat} {s : Footprint width}
    {before after : Memory} {r : ByteRange}
    (frame : before.WritesWithin after s.memory.MayCover)
    (miss : s.overlapsMem r = some false) :
    after.readBytes r.base r.size = before.readBytes r.base r.size :=
  Proofs.X86.ABI.Contract.Machine.read_eq frame miss

namespace MemoryValue

variable {α : Type} {v : MemoryValue α} {rep : α → List Byte → Prop} {b a : Memory}

theorem Read.forget (h : v.Read rep b) : v.forget.Read rep b :=
  h.elim fun bs hb => ⟨bs, hb.1, by simp [Agrees, MemoryValue.forget]⟩

theorem Written.forget (h : v.Written rep b a) : v.forget.Written rep b a :=
  ⟨h.1, h.2.elim fun bs hb => ⟨bs, hb.1, by simp [Agrees, MemoryValue.forget]⟩⟩

theorem Read.represents (h : v.Read rep b) {x : α} (hx : v.value = some x) :
    ∃ bs, b.readBytes v.range.base v.range.size = some bs ∧
      bs.length = v.range.size ∧ rep x bs :=
  h.elim fun bs hb => ⟨bs, hb.1, Memory.readWith_length hb.1, hb.2 x hx⟩

theorem Written.represents (h : v.Written rep b a) {x : α} (hx : v.value = some x) :
    ∃ bs, Memory.readBacking a.bytes v.range.base v.range.size = some bs ∧
      bs.length = v.range.size ∧ rep x bs :=
  h.2.elim fun bs hb => ⟨bs, hb.1, Memory.readBacking_length hb.1, hb.2 x hx⟩

/-- A successful concrete store gives both a typed observation and a frame. -/
theorem written_of_writeBytes {bs : List Byte} (len : bs.length = v.range.size)
    (h : b.writeBytes v.range.base bs = some a) (hv : v.Agrees rep bs) :
    v.Written rep b a ∧ b.WritesWithin a v.range.Contains :=
  Proofs.X86.ABI.Contract.Machine.written v len h hv

variable {decode : List Byte → Option α} {r : ByteRange}

theorem load?_sound (sound : ∀ bs x, decode bs = some x → rep x bs)
    (h : load? decode b r = some v) : v.range = r ∧ v.Read rep b :=
  Proofs.X86.ABI.Contract.Machine.load_sound sound h

theorem output?_sound (sound : ∀ bs x, decode bs = some x → rep x bs)
    (h : output? decode b a r = some v) : v.range = r ∧ v.Written rep b a :=
  Proofs.X86.ABI.Contract.Machine.output_sound sound h

end MemoryValue

namespace Contract.Projection

variable {R I S T : Type} {width : R → Nat} {d : Contract I S S width}
  {c : Contract I T T width}

/-- A projection with the same state map at both boundaries is a forward simulation. -/
theorem sim (p : d.Projection c) (h : p.before = p.after) :
    Sim Relator.set d.toFrag c.toFrag Eq (fun s t => p.before s = t) :=
  Proofs.X86.ABI.Contract.Machine.sim p h

/-- To substitute a finer specification, additionally prove that its entry
condition is no stronger and its bound on all writes refines the coarse one. -/
theorem sub (p : d.Projection c) (h : p.before = p.after) (i : I)
    (fine : S → Ranges ByteRange) (coarse : T → Ranges ByteRange)
    (entry : ∀ s, (c.toSpec i coarse).entry (p.before s) → (d.toSpec i fine).entry s)
    (writes : ∀ s, (fine s).Refines (coarse (p.before s))) :
    (d.toSpec i fine).Sub ((c.toSpec i coarse).comap p.before) where
  entry := entry
  footprint s a _ := (writes s).mayCover a
  post _ _ _ ht := by simpa only [toSpec, FnContract.Spec.comap, h] using p.step ht

end Contract.Projection
end Silmaril.X86.ABI
