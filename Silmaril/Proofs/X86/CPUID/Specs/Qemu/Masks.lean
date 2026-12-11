module

public import Silmaril.X86.CPUID.Specs.Qemu.Defs

public section
namespace Silmaril.Proofs.X86.CPUID.Specs

open Silmaril.X86.CPUID.Specs

variable {p : QueryPolicy} {c : Oracle} {k : WordConstraint} {f : FeatureNeed}

theorem required_feature (h : k.accepts p c) (hw : k.word = f.location.1)
    (hb : k.required.toNat.testBit f.location.2.val) : f.present p c := by
  simp only [WordConstraint.accepts, Bool.and_eq_true, beq_iff_eq, hw] at h
  have he := congrArg (fun v : UInt32 => v.toNat.testBit f.location.2.val) h.1.2
  simp only [UInt32.toNat_and, Nat.testBit_and, hb, Bool.and_true] at he
  exact Bool.and_eq_true_iff.mpr ⟨h.1.1, he⟩

theorem excluded_feature (h : k.accepts p c) (hw : k.word = f.location.1)
    (hb : k.excluded.toNat.testBit f.location.2.val) : f.present p c = false := by
  simp only [WordConstraint.accepts, Bool.and_eq_true, beq_iff_eq, hw] at h
  have he := congrArg (fun v : UInt32 => v.toNat.testBit f.location.2.val) h.2
  simp only [UInt32.toNat_and, Nat.testBit_and, hb, Bool.and_true] at he
  have hz : f.advertised (c f.coord.query) = false := by
    simpa [FeatureNeed.advertised, FeatureNeed.coord, Coordinate.read] using he
  simp [FeatureNeed.present, hz]

end Silmaril.Proofs.X86.CPUID.Specs
