module

public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
public import Silmaril.X86.Features.Ext.X87.Arith
import Silmaril.Proofs.X86.Features.Ext.X87.Extended80.Interpretation

/-! # Agreement of x87 register arithmetic with the standard hardware reading -/

public section

namespace Silmaril.X86.Features.Fpu

open Silmaril.Numeric.Ieee754 hiding classify

/-- The register classifier retains the original NaN image and rejects exactly
the unsupported classes. Its finite pair is the exact dyadic magnitude. -/
theorem classify_toBits (x : X87Extended80) :
    classify x.toBits =
      match x.classify with
      | .zero => .zero x.sign
      | .denormal | .pseudoDenormal | .normal =>
        .fin x.sign x.significand.toNat ((max x.exponent 1 : Nat) - (16446 : Int))
      | .infinity => .inf x.sign
      | .quietNaN | .signalingNaN => .nan x.toBits
      | .unnormal | .pseudoInfinity | .pseudoNaN => .unsupported :=
  Proofs.X86.Features.Ext.X87.Extended80.classify_toBits x

/-- Interpret the arithmetic engine's finite result without invoking rounding. -/
theorem datum_of_fin (x : X87Extended80) (s : Bool) (m : Nat) (e : Int)
    (h : classify x.toBits = .fin s m e) :
    x.datum = .fin s ((m : ℚ) * 2 ^ e) :=
  Proofs.X86.Features.Ext.X87.Extended80.datum_of_fin x s m e h

/-- Pseudo-denormals count as denormal operands *before* normalization. -/
theorem isDenormal80_toBits (x : X87Extended80) :
    isDenormal80 x.toBits = true ↔ x.classify = .denormal ∨ x.classify = .pseudoDenormal :=
  Proofs.X86.Features.Ext.X87.Extended80.isDenormal80_toBits x

theorem isNaN80_toBits (x : X87Extended80) :
    isNaN80 x.toBits = Std.X87.isNaN .hardware x.fields :=
  Proofs.X86.Features.Ext.X87.Extended80.isNaN80_toBits x

theorem isSNaN80_toBits (x : X87Extended80) :
    isSNaN80 x.toBits = true ↔ x.classify = .signalingNaN :=
  Proofs.X86.Features.Ext.X87.Extended80.isSNaN80_toBits x

end Silmaril.X86.Features.Fpu
