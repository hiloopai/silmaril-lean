module

public import Silmaril.X86.Registers.ABI.Thms
public import Silmaril.X86.Registers.Fragment.Thms
public import Silmaril.X86.Registers.Write.Thms

/-! Exercise typed alias widths, reads, updates, and supplied extra state. -/

namespace Silmaril.X86.Registers

example : RegisterSet.core .fsBase && !(RegisterSet.core (.segment .fs)) := rfl
example : RegisterSet.features .rflags = false := rfl
example : RegisterSet.core (.xmm 0) = false := rfl
example : RegisterSet.features (.xmm 31) := rfl
example : RegisterSet.legacyTest (.test .tr6) && !(RegisterSet.legacyTest .tr) := rfl
example : RegisterSet.gpr .rip = false := rfl
example : RegisterSet.pointers .ip := rfl
example : RegisterSet.gpr8 .r14b := rfl
example : Register.fpuControl.width = 16 := rfl
example : Register.gdtr.width = 80 := rfl

private def sample : State :=
  ⟨fun _ => 0x1122334455667788, 0, ⟨none, none, none, none, none, none⟩, 0⟩

example : ((GprView.hi 0).write sample 0xaa).read .rax = 0x112233445566aa88 := rfl
example : ((GprView.lo .rax).write sample 0xbb).read .rax = 0x11223344556677bb := rfl
example : ((GprView.w .rax).write sample 0xccdd).read .rax = 0x112233445566ccdd := rfl
example : ((GprView.d .rax).write sample 0xdeadbeef).read .rax = 0xdeadbeef := rfl
example : (GprView.hi 3).parent = .rbx := rfl

example (s : State) (sel : Registers RegisterSet.segments) :
    let f := WithExtra.mk s sel
    letI := supplement (F := State) (S := RegisterSet.core) (T := RegisterSet.segments)
    selected (RegisterSet.subset_union_right RegisterSet.core RegisterSet.segments) f
      ⟨.segment .fs, rfl⟩ = sel ⟨.segment .fs, rfl⟩ := rfl

example (s : Features.State) (i : Fin 8) :
    readFeatures s (.st i) rfl = s.x87.regs (s.x87.phys i) := rfl

/-- A schema footprint has exactly the same storage interface as a
dependent observation on that schema's keys. -/
example (ks : Machine.ArchFragment.X86.Key → Bool) (s : Features.State) :
    Machine.ArchFragment.X86.schema.Storage ks :=
  Machine.ArchFragment.Implements.read (S := ks) s

example : intArgs sysv64 .rdi && !(intArgs sysv64 .edi) := rfl
example : intReturns sysv64 .rdx && calleeSaved sysv64 .rbx := rfl

end Silmaril.X86.Registers
