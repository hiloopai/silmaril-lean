module

public import Silmaril.X86.CPUID.Pages.Other
import Silmaril.Proofs.X86.CPUID.Pages.Selectors

/-! # Coverage of allocated page IDs and the AVX2 query guard -/

public section

namespace Silmaril.X86.CPUID.Pages

/-- At least one surveyed profile describes the initial record of each named function.
    This is independent of the existence of a machine supporting the function. -/
theorem PageId.has_layout (id : PageId) (w : CPUIDWords) :
    ((Intel.schema? id 0 w).isSome || (AMD.schema? id 0 w).isSome) = true := by
  cases id <;> first | rfl | (simp only [Intel.schema?]; split <;> rfl)

theorem Data.avx2_eq (x : PageId.At .structuredFeatures 0) (p : Profile) :
    x.flag? p "avx2" = some (Data.avx2 x) := by
  cases p <;> rfl

theorem Data.avx2_other (n : UInt32) (h : n ≠ 0) (p : Profile)
    (x : PageId.At .structuredFeatures n) : x.flag? p "avx2" = none :=
  Proofs.X86.CPUID.Pages.avx2_other n h p x

end Silmaril.X86.CPUID.Pages
