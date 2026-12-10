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

/-! ## Word results and register compatibility -/

theorem Extended80.Result.ofPacked_toPacked (r : Extended80.Result) :
    .ofPacked r.toPacked = r := by
  simp only [Result.ofPacked, Result.toPacked, X87Extended80.ofBits_toBits]

theorem Extended80.Result.toPacked_ofPacked (r : Out) :
    (Extended80.Result.ofPacked r).toPacked = r := by
  simp only [Result.ofPacked, Result.toPacked, X87Extended80.toBits_ofBits]

/-- The original packed branches, including independent field truncation by `mk80`. -/
theorem pack80_eq (s : Bool) (q : Nat) (k : Int) :
    pack80 s q k =
      if q = 0 then zero80 s
      else if lead q k ≥ -16382 then
        mk80 s (lead q k + 16383).toNat
          (if bitlen q ≤ 64 then q <<< (64 - bitlen q) else q >>> (bitlen q - 64))
      else mk80 s 0 (q <<< (k + 16445).toNat) := by
  unfold pack80 Extended80.packRounded
  dsimp only
  split_ifs <;> rfl

/-- Every field of the previous packed rounding result, in every rounding direction. -/
theorem roundExt_eq (p : Nat) (rc : RC) (s : Bool) (m : Nat) (e : Int)
    (sticky : Bool) (exc : Exc) :
    roundExt p rc s m e sticky exc =
      match round (Fmt.ext p) rc s m e sticky with
      | .overflow =>
        if rc.overflowsToInf s then ⟨inf80 s, { exc with oe := true, pe := true }, true, false⟩
        else
          let mq := (Fmt.ext p).maxQ
          ⟨pack80 s mq.1 mq.2, { exc with oe := true, pe := true }, false, false⟩
      | .finite r tiny =>
        ⟨pack80 s r.q r.k, { exc with ue := tiny && r.inexact, pe := r.inexact }, r.up, tiny⟩ := by
  unfold roundExt Extended80.roundExt
  cases round (Fmt.ext p) rc s m e sticky <;> dsimp only
  all_goals first | rfl | split <;> rfl

/-- Connect a precision-specific finite rounding proof directly to the word result. -/
theorem Extended80.roundExt_finite {p : Nat} {rc : RC} {s : Bool} {m : Nat} {e : Int}
    {sticky : Bool} (exc : Exc) {r : Rounded} {tiny : Bool}
    (h : round (Fmt.ext p) rc s m e sticky = .finite r tiny) :
    Extended80.roundExt p rc s m e sticky exc =
      ⟨Extended80.packRounded s r.q r.k, { exc with ue := tiny && r.inexact, pe := r.inexact },
        r.up, tiny⟩ := by
  rw [Extended80.roundExt, h]

theorem roundExt_finite {p : Nat} {rc : RC} {s : Bool} {m : Nat} {e : Int}
    {sticky : Bool} (exc : Exc) {r : Rounded} {tiny : Bool}
    (h : round (Fmt.ext p) rc s m e sticky = .finite r tiny) :
    roundExt p rc s m e sticky exc =
      ⟨pack80 s r.q r.k, { exc with ue := tiny && r.inexact, pe := r.inexact }, r.up, tiny⟩ := by
  rw [roundExt_eq, h]

end Silmaril.X86.Features.Fpu
