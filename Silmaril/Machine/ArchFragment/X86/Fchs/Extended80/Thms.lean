module

public import Silmaril.Machine.ArchFragment.X86.Fchs.Thms
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms

/-! # Fetched FCHS on the common x87 double-extended register image -/

public section

namespace Silmaril.Machine.ArchFragment.X86.Fchs

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86 (Word)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

/-- The two-word carrier and the fragment split the same register image. -/
theorem fields_ofBits (v : BitVec 80) : (X87Extended80.ofBits v).fields = fields80 v := by
  rw [X87Extended80.fields_eq_ofNat, X87Extended80.toBits_ofBits]
  rfl

/-- Interpret the original image using the standard hardware reading. -/
theorem datum_ofBits (v : BitVec 80) : (X87Extended80.ofBits v).datum = decode80 v := by
  rw [X87Extended80.datum, fields_ofBits]
  rfl

/-- Only the high bit of the sign/exponent word changes. Even unsupported images survive. -/
theorem ofBits_flip (v : BitVec 80) :
    let a := X87Extended80.ofBits v
    X87Extended80.ofBits (v ^^^ (1#80 <<< 79)) = { a with signExp := a.signExp ^^^ 0x8000 } := by
  simp only [X87Extended80.ofBits, BitVec.extractLsb'_xor,
    show (1#80 <<< 79).extractLsb' 0 64 = 0#64 by decide, BitVec.xor_zero]
  rfl

/-- Sign change leaves all ten encoding classes distinct. -/
theorem classify_flip (v : BitVec 80) :
    (X87Extended80.ofBits (v ^^^ (1#80 <<< 79))).classify = (X87Extended80.ofBits v).classify := by
  simp only [X87Extended80.classify, fields_ofBits, fields_flip]
  rfl

/-- For an occupied ST(0) with x87 enabled and ES clear, read the fetched FCHS result
through the lossless codec. No canonicalization, rounding or operand-class restriction. -/
theorem step_extended80 {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xE0])
    (hx : F.has .x87 = true) (hp : pendingMF m.state.x87 = false)
    (hn : empty m.state.x87 0 = false) :
    ∃ y, Silmaril.X86.Features.step F exts exit m =
        .retired ⟨(m.state.setX87 y).advance 2, m.memory⟩ ∧
      fchsX87 m.state.x87 = .ok y ∧
      let a := X87Extended80.ofBits (m.state.x87.st 0)
      let b := X87Extended80.ofBits (y.st 0)
      b = { a with signExp := a.signExp ^^^ 0x8000 } ∧
        b.classify = a.classify ∧ b.datum = a.datum.neg := by
  obtain ⟨hr, hy, _, _, hst, hneg⟩ := step_neg (exit := exit) hd he hf hx hp hn
  exact ⟨_, hr, hy, hst.symm ▸ ofBits_flip _, hst.symm ▸ classify_flip _,
    by simpa only [datum_ofBits] using hneg⟩

end Silmaril.Machine.ArchFragment.X86.Fchs
