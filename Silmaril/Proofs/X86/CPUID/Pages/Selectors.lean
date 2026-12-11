module

public import Silmaril.X86.CPUID.Pages.Other

public section

namespace Silmaril.Proofs.X86.CPUID.Pages

open Silmaril.X86.CPUID.Pages

theorem avx2_other (n : UInt32) (h : n ≠ 0) (p : Profile) (x : PageId.At .structuredFeatures n) :
    x.flag? p "avx2" = none := by
  have h' : n.toNat ≠ 0 := fun hn => h (UInt32.toNat_inj.mp hn)
  have hl : x.lookup? p "avx2" = none := by
    cases p
    · change (Intel.schema? .structuredFeatures n.toNat x.words).bind _ = none
      match n.toNat, h' with
      | 0, hn => contradiction
      | 1, _ | 2, _ | _ + 3, _ => rfl
    · change (AMD.schema? .structuredFeatures n.toNat x.words).bind _ = none
      match n.toNat, h' with
      | 0, hn => contradiction
      | 1, _ | _ + 2, _ => rfl
  simp [Data.flag?, hl]

end Silmaril.Proofs.X86.CPUID.Pages
