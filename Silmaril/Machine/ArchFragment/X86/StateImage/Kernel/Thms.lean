module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Kernel.Codec
public import Silmaril.Machine.ArchFragment.X86.StateImage.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.StateImage.Kernel.TLS

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Kernel

theorem pack_read (x : Image descriptor) :
    pack (base x) (limit x) (access x) (flags x) = x :=
  Proofs.Machine.ArchFragment.X86.StateImage.Kernel.pack_read x

theorem read_pack (b : BitVec 32) (l : BitVec 20) (a : BitVec 8) (f : BitVec 4) :
    base (pack b l a f) = b ∧ limit (pack b l a f) = l ∧
    access (pack b l a f) = a ∧ flags (pack b l a f) = f :=
  Proofs.Machine.ArchFragment.X86.StateImage.Kernel.read_pack b l a f

/-- The byte count cannot distinguish the two kernel configurations. -/
theorem thread_size (shadow : Shadow) (extent : Nat) :
    (thread shadow extent).size = 320 + extent := by
  cases shadow <;> simp only [thread, Layout.size, fields, descriptor, shadowFields, shstk, fpu,
    fpstate, permission, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil] <;> omega

end Silmaril.Machine.ArchFragment.X86.StateImage.Kernel
