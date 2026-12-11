module

public import Silmaril.Machine.ArchFragment.X86.Fchs.Defs
public import Silmaril.Machine.ArchFragment.X86.Thms
public import Silmaril.X86.Features.Ext.X87.Lattice

/-! # FCHS from fetched bytes to the standard x87 value -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.Fchs

open Silmaril.Machine.ArchFragment.X86 Silmaril.Machine.ArchFragment.X86.Fchs
open Silmaril.Numeric.Ieee754
open Silmaril.X86 (Word fetchWindow maxInstrLength fetchBytes_prefix_fetchWindow)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

private theorem fields80_slices (v : BitVec 80) :
    fields80 v = ⟨v.getLsbD 79, (v.extractLsb' 64 15).toNat, (v.extractLsb' 0 64).toNat⟩ := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem fields_flip (v : BitVec 80) :
    fields80 (v ^^^ (1#80 <<< 79)) = { fields80 v with sign := !(fields80 v).sign } := by
  rw [fields80_slices, fields80_slices, BitVec.getLsbD_xor, BitVec.extractLsb'_xor,
    BitVec.extractLsb'_xor]
  rw [show (1#80 <<< 79).getLsbD 79 = true by decide,
    show (1#80 <<< 79).extractLsb' 64 15 = 0#15 by decide,
    show (1#80 <<< 79).extractLsb' 0 64 = 0#64 by decide]
  simp only [BitVec.xor_zero, Bool.xor_true]

theorem decode_flip (v : BitVec 80) :
    decode80 (v ^^^ (1#80 <<< 79)) = (decode80 v).neg := by
  unfold decode80
  rw [fields_flip]
  generalize fields80 v = b
  have hc : Std.X87.classify { b with sign := !b.sign } = Std.X87.classify b := rfl
  unfold Std.X87.decode
  rw [hc]
  cases Std.X87.classify b <;> rfl

theorem step_eq {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xE0]) :
    Silmaril.X86.Features.step F exts exit m =
      if F.has .x87 then
        match arch.sem .fchs m.state with
        | .ok t => .retired ⟨t.advance 2, m.memory⟩
        | .error f => .fault f
      else .featureUD .x87 := by
  obtain ⟨more, hw⟩ := fetchBytes_prefix_fetchWindow hf (limit := maxInstrLength) (by decide)
  have hdec : Fpu.decode (fetchWindow m.memory maxInstrLength m.state.core.rip.toNat) =
      some (.nullary .fchs, 2) := by
    rw [← hw]
    exact Fpu.decode_encode_append (.nullary .fchs) more
  rw [Fpu.step_ext hd he hdec (Process.Memory.readWith_permitted hf)]
  unfold extStep
  rw [show Fpu.ext.requires (.nullary .fchs) = [.x87] from rfl]
  by_cases hx : F.has .x87
  · simp only [FeatureSet.missing, hx, ↓reduceIte]
    rw [Fpu.ext_exec, fchs_exec]
    cases arch.sem .fchs m.state <;> rfl
  · simp [FeatureSet.missing, hx]

private theorem write_top (x : X87) (v : BitVec 80) :
    (setC1 (raise (writeSt x 0 v) {}) false).top = x.top := by
  simp only [X87.top, setC1, setC, setStatus, Fpu.setBit16, Bool.false_eq_true, ↓reduceIte,
    raise, writeSt, setPhysTag, show ({} : Fpu.Exc).bits = 0#16 from rfl, BitVec.or_zero]
  split <;> simp only [BitVec.extractLsb'_and, BitVec.extractLsb'_or,
    show (~~~(1#16 <<< 9)).extractLsb' 11 3 = BitVec.allOnes 3 by decide,
    show (0x8080 : BitVec 16).extractLsb' 11 3 = 0#3 by decide, BitVec.or_zero, BitVec.and_allOnes]

theorem step_neg {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xE0])
    (hx : F.has .x87 = true) (hp : pendingMF m.state.x87 = false)
    (hn : empty m.state.x87 0 = false) :
    let x := m.state.x87
    let v := x.st 0 ^^^ (1#80 <<< 79)
    let y := setC1 (raise (writeSt x 0 v) {}) false
    Silmaril.X86.Features.step F exts exit m = .retired ⟨(m.state.setX87 y).advance 2, m.memory⟩ ∧
      fchsX87 x = .ok y ∧ y.top = x.top ∧ y.control = x.control ∧ y.st 0 = v ∧
      decode80 (y.st 0) = (decode80 (x.st 0)).neg := by
  intro x v y
  have hy : fchsX87 m.state.x87 = .ok y := by
    simp [fchsX87, hp, hn, Fpu.effective, preHolds, y, v, x]
  have ht : y.top = x.top := write_top x v
  have hs : y.st 0 = v := by
    have hphys : y.phys 0 = x.phys 0 := by simp only [X87.phys, ht]
    rw [X87.st, hphys]
    simp [y, setC1, setC, setStatus, raise, writeSt, setPhysTag]
  refine ⟨?_, hy, ht, rfl, hs, ?_⟩
  · rw [step_eq hd he hf, ite_eq_left hx, fchs_sem, hy]
    rfl
  · rw [hs]
    exact decode_flip _

end Silmaril.Proofs.Machine.ArchFragment.X86.Fchs
