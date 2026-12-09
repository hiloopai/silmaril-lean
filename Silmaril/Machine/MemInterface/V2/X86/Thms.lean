module

public import Silmaril.Machine.MemInterface.V2.X86.Defs
public import Silmaril.Machine.MemInterface.V2.Fence.Thms
public import Silmaril.Machine.MemInterface.FenceKind.Thms

/-!
# Theorems for the x86 V2 interface

Properties of the x86 and no-fence V2 interface instances.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.X86

open CategoryTheory
open FenceKind (FenceKindCat)
open V2.Fence (fenceFunctor)

/-! ## No-fence inclusion -/

/-- The no-fence-to-x86 morphism maps read commands to themselves. -/
@[simp]
theorem noFenceToX86_read (n nt : ℕ)
    (req : V2.MemRequest n nt 64 Unit X86AccessDescriptor) :
    noFenceToX86.cmdMap (.read n nt req) = .read n nt req := rfl

/-- The no-fence-to-x86 morphism maps write commands to themselves. -/
@[simp]
theorem noFenceToX86_write (n nt : ℕ)
    (req : V2.MemRequest n nt 64 Unit X86AccessDescriptor)
    (d : Fin n → UInt8) (t : Fin nt → Bool) :
    noFenceToX86.cmdMap (.write n nt req d t) = .write n nt req d t := rfl

/-- There are no reachable barrier commands in the no-fence interface:
any barrier command has an impossible fence kind `PEmpty`. -/
theorem noFenceInterface_no_barrier :
    ∀ (k : PEmpty), (V2.Cmd.barrier k : V2.Cmd noFenceConfig) = V2.Cmd.barrier k :=
  fun k => k.elim

/-- Any fence-induced morphism from `noFenceInterface` to `x86Interface` equals
`noFenceToX86`, since the source of the renaming is `PEmpty` (initial). -/
theorem noFenceToX86_unique_of_fence_induced
    (ρ : (⟨PEmpty⟩ : FenceKindCat) ⟶ ⟨X86FenceKind⟩) :
    (fenceFunctor x86BaseConfig).map ρ = noFenceToX86 :=
  congrArg (fenceFunctor x86BaseConfig).map
    (FenceKind.FenceKindCat.initialHom_unique ⟨X86FenceKind⟩ ρ)

/-! ## x86 fence kinds -/

/-- The three x86 fence kinds are distinct. -/
theorem x86FenceKind_distinct :
    (.mfence : X86FenceKind) ≠ .lfence ∧
    (.mfence : X86FenceKind) ≠ .sfence ∧
    (.lfence : X86FenceKind) ≠ .sfence := by decide

/-- The three x86 fence kinds exhaust `X86FenceKind`. -/
theorem x86FenceKind_cases (k : X86FenceKind) :
    k = .mfence ∨ k = .lfence ∨ k = .sfence := by
  cases k <;> simp

/-! ## Access descriptor classifier laws -/

/-- `readAcc` is an explicit access. -/
@[simp] theorem readAcc_isExplicit : readAcc.isExplicit = true := rfl

/-- `readAcc` is not an instruction fetch. -/
@[simp] theorem readAcc_isIfetch : readAcc.isIfetch = false := rfl

/-- `readAcc` is standalone (non-atomic). -/
@[simp] theorem readAcc_isStandalone : readAcc.isStandalone = true := rfl

/-- `writeAcc` is an explicit access. -/
@[simp] theorem writeAcc_isExplicit : writeAcc.isExplicit = true := rfl

/-- `atomicReadAcc` is an atomic RMW. -/
@[simp] theorem atomicReadAcc_isAtomicRMW : atomicReadAcc.isAtomicRMW = true := rfl

/-- `atomicWriteAcc` is an atomic RMW. -/
@[simp] theorem atomicWriteAcc_isAtomicRMW : atomicWriteAcc.isAtomicRMW = true := rfl

/-- `ifetchAcc` is an instruction fetch. -/
@[simp] theorem ifetchAcc_isIfetch : ifetchAcc.isIfetch = true := rfl

/-- `ifetchAcc` is not an explicit data access. -/
@[simp] theorem ifetchAcc_isExplicit : ifetchAcc.isExplicit = false := rfl

end Silmaril.Machine.MemInterface.V2.X86
