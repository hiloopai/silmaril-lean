module

public import Silmaril.Machine.X86.Debuglink.Defs
import Silmaril.Proofs.Machine.X86.Debuglink.Caller
import Silmaril.Proofs.Machine.X86.Debuglink.Execution

/-! Total correctness of the pinned addNumbers leaf under unified x86-64 fetch. -/

public section

namespace Silmaril.X86.Debuglink

/-- At any load address, nine instructions retire and RET pops the original
caller link. This includes the exact data trace and every intermediate frame. -/
theorem addNumbers {m : MState} {link : Word}
    (code : Ext.Loaded m.memory m.core.rip bytes) (stack : CallStack m link) :
    ∃ mid t, Ext.Runs link 9 m mid ∧ Ext.step link mid = .returned t ∧ Post m link t :=
  Silmaril.Proofs.Machine.X86.Debuglink.addNumbers code stack

/-- The native machine has exactly one returning outcome. -/
theorem returns {m : MState} {link : Word}
    (code : Ext.Loaded m.memory m.core.rip bytes) (stack : CallStack m link) :
    ∃ t, Post m link t ∧ ∀ u, Ext.Returns link m u ↔ u = t := by
  obtain ⟨_, t, run, ret, post⟩ := addNumbers code stack
  exact ⟨t, post, Ext.returns_iff_eq run ret⟩

/-- Unsigned arithmetic on the two low words, including overflow. -/
theorem Post.sum_mod {m t : MState} {link : Word} (h : Post m link t) :
    (t.core.read .rax).toNat =
      ((m.core.read .rdi).toNat % 2^32 + (m.core.read .rsi).toNat % 2^32) % 2^32 := by
  rw [h.rax]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- The three store descriptors cover exactly the 16 bytes below entry RSP. -/
theorem writes_exact (s addr : Nat) (lo : 16 ≤ s) :
    MemEvent.writeSet (accesses s) addr ↔ scratch s addr := by
  simp [MemEvent.writeSet, accesses, MemEvent.Kind.writes, MemEvent.Event.Covers, scratch]
  omega

/-- An admissible entry for arbitrary full register arguments and caller link. -/
theorem caller_valid (x y link : Word) :
    let m := caller x y link
    m.core.read .rdi = x ∧ m.core.read .rsi = y ∧
    Ext.Loaded m.memory m.core.rip bytes ∧ CallStack m link :=
  Silmaril.Proofs.Machine.X86.Debuglink.caller_valid x y link

end Silmaril.X86.Debuglink
