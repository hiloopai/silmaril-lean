module

public import Silmaril.Machine.ArchFragment.X86.Fchs.Defs
public import Silmaril.Machine.ArchFragment.X86.Thms
public import Silmaril.X86.Features.Ext.X87.Lattice
import Silmaril.Proofs.Machine.ArchFragment.X86.Fchs

/-! # The register fragment for FCHS at the feature machine's RIP -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.Fchs

open Silmaril.X86 (Word)
open Silmaril.X86.Features Silmaril.X86.Features.Fpu.X87Ops

/-- The sign changes and every exponent and significand bit is preserved, including NaN payloads. -/
theorem fields_flip (v : BitVec 80) :
    fields80 (v ^^^ (1#80 <<< 79)) = { fields80 v with sign := !(fields80 v).sign } :=
  Proofs.Machine.ArchFragment.X86.Fchs.fields_flip v

/-- All 80-bit images satisfy the standard hardware reading's value-level negation law. -/
theorem decode_flip (v : BitVec 80) :
    decode80 (v ^^^ (1#80 <<< 79)) = (decode80 v).neg :=
  Proofs.Machine.ArchFragment.X86.Fchs.decode_flip v

/-- Fetch just D9 E0 at RIP. With disjoint decoders including the x87 lane, the feature
check precedes the fragment. A success advances RIP by two and keeps memory. A fault
has the same payload and no successor. The rest of the fetch window is unrestricted. -/
theorem step_eq {F : FeatureSet} {exts : List Extension} {exit : Word} {m : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : Fpu.ext ∈ exts)
    (hf : m.memory.fetchBytes m.state.core.rip.toNat 2 = some [0xD9, 0xE0]) :
    Silmaril.X86.Features.step F exts exit m =
      if F.has .x87 then
        match arch.sem .fchs m.state with
        | .ok t => .retired ⟨t.advance 2, m.memory⟩
        | .error f => .fault f
      else .featureUD .x87 :=
  Proofs.Machine.ArchFragment.X86.Fchs.step_eq hd he hf

/-- With x87 enabled, ES clear and ST(0) occupied, the fetched instruction retires.
The resulting x87 state is the fragment result, so `fchsX87_regs` applies to every
other physical slot. No assumption on the control word or the register image is needed. -/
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
      decode80 (y.st 0) = (decode80 (x.st 0)).neg :=
  Proofs.Machine.ArchFragment.X86.Fchs.step_neg hd he hf hx hp hn

end Silmaril.Machine.ArchFragment.X86.Fchs
