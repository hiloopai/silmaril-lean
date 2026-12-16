module

public import Silmaril.Dwarf.Frame.Scalar.Defs
import Silmaril.Proofs.Dwarf.Frame.Scalar

/-! # Scalar call-frame recovery and correctness at the sampled PC -/

public section

namespace Silmaril.Dwarf.Frame

/-- Scalar evaluation delegates to Location only in the little-endian profile. -/
theorem scalarEvaluator_iff (e : Wire.Endian) (m : Machine) (seed : Option Nat)
    (block : List UInt8) (v : Nat) :
    scalarEvaluator e m seed block = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load seed block = .ok v :=
  Silmaril.Proofs.Dwarf.Frame.scalar_eq e m seed block v

/-- The CFA expression starts with an empty stack. -/
theorem CfaRule.expression_iff (e : Wire.Endian) (m : Machine) (block : List UInt8) (v : Nat) :
    (CfaRule.expression block).recover m (scalarEvaluator e) = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load none block = .ok v :=
  Silmaril.Proofs.Dwarf.Frame.scalar_cfa e m block v

/-- The stack begins with the CFA. Its result is the caller value. -/
theorem Rule.valExpression_iff (e : Wire.Endian) (m : Machine) (block : List UInt8) (cfa r v : Nat) :
    (Rule.valExpression block).recover m cfa r (scalarEvaluator e) = .ok v ↔
      e = .little ∧ Location.evalScalar m.width.bytes m.reg m.load (some cfa) block = .ok v :=
  Silmaril.Proofs.Dwarf.Frame.scalar_value e m block cfa r v

/-- A rule computing an address additionally needs a word at that address. -/
theorem Rule.expression_iff (e : Wire.Endian) (m : Machine) (block : List UInt8) (cfa r v : Nat) :
    (Rule.expression block).recover m cfa r (scalarEvaluator e) = .ok v ↔
      e = .little ∧ ∃ a, Location.evalScalar m.width.bytes m.reg m.load (some cfa) block = .ok a ∧
        m.WordHolds a v :=
  Silmaril.Proofs.Dwarf.Frame.scalar_address e m block cfa r v

/-- Relate successful section validation to a property of the decoded FDE and
the independent observations, without a compiled table on the specification side. -/
theorem validateFrame_iff (e : Wire.Endian) (bytes : ByteArray) (sample : Sample)
    (legacyWidth : Option Width) :
    validateFrame e bytes sample legacyWidth = .ok (.ok ()) ↔
      ∃ s, decodeFrame e bytes legacyWidth = .ok s ∧
        s.CorrectAt sample.pc sample.machine sample.caller (scalarEvaluator e) :=
  Silmaril.Proofs.Dwarf.Frame.frame_ok e bytes sample legacyWidth

end Silmaril.Dwarf.Frame
