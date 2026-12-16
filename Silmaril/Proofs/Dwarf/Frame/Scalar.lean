module

public import Silmaril.Dwarf.Frame.Scalar.Defs
import Silmaril.Dwarf.Frame.Decoder.Thms
import Silmaril.Dwarf.Frame.Recovery.Thms
import Silmaril.Dwarf.Location.Thms

public section

namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame

theorem scalar_eq (e : Wire.Endian) (m : Machine) (seed : Option Nat)
    (block : List UInt8) (v : Nat) :
    scalarEvaluator e m seed block = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load seed block = .ok v := by
  cases e <;> simp [scalarEvaluator]
  cases Location.evalScalar m.width.bytes m.reg m.load seed block <;> simp [Except.mapError]

private theorem bounded_scalar (e : Wire.Endian) (m : Machine) (seed : Option Nat)
    (block : List UInt8) (v : Nat) :
    (scalarEvaluator e m seed block = .ok v ∧ v < m.width.limit) ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load seed block = .ok v := by
  rw [scalar_eq]
  exact ⟨And.left, fun h => ⟨h, (Location.evalScalar_lt _ _ _ _ _ _ h.2).2⟩⟩

theorem scalar_cfa (e : Wire.Endian) (m : Machine) (block : List UInt8) (v : Nat) :
    (CfaRule.expression block).recover m (scalarEvaluator e) = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load none block = .ok v := by
  rw [CfaRule.recover_iff, CfaRule.Holds]
  exact bounded_scalar e m none block v

theorem scalar_value (e : Wire.Endian) (m : Machine) (block : List UInt8) (cfa r v : Nat) :
    (Rule.valExpression block).recover m cfa r (scalarEvaluator e) = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load (some cfa) block = .ok v := by
  rw [Rule.recover_iff, Rule.Holds]
  exact bounded_scalar e m (some cfa) block v

theorem scalar_address (e : Wire.Endian) (m : Machine) (block : List UInt8) (cfa r v : Nat) :
    (Rule.expression block).recover m cfa r (scalarEvaluator e) = .ok v ↔
      e = .little ∧ ∃ a, Location.evalScalar m.width.bytes m.reg m.load (some cfa) block = .ok a ∧
        m.WordHolds a v := by
  simp only [Rule.recover_iff, Rule.Holds, scalar_eq, and_assoc, exists_and_left]

theorem frame_ok (e : Wire.Endian) (bytes : ByteArray) (sample : Sample)
    (legacyWidth : Option Width) :
    validateFrame e bytes sample legacyWidth = .ok (.ok ()) ↔
      ∃ s, decodeFrame e bytes legacyWidth = .ok s ∧
        s.CorrectAt sample.pc sample.machine sample.caller (scalarEvaluator e) := by
  unfold validateFrame
  cases hs : decodeFrame e bytes legacyWidth with
  | error err => simp [Except.map]
  | ok s =>
    simpa [Except.map] using s.validateAt_iff (decodeFrame_linked _ _ _ hs)
      sample.pc sample.machine sample.caller (scalarEvaluator e)

end Silmaril.Proofs.Dwarf.Frame
