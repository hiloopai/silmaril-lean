module

public import Silmaril.X86.Ext8.Basic

/-!
# Register ADD for the fixed x86-64 form `00 c1`

These are independent handwritten Lean fragments of three Sail helpers.
The operands have already been selected, destination CL first and source AL
second. Only Tiny needs an incoming flag. See [the clause map](README.md)
for the pins, arithmetic specializations and exclusions.
-/

@[expose] public section

namespace Silmaril.Machine.X86.SailAdd8

open Silmaril.X86 (Byte ConcreteFlags State)

/-- The entire comparison at the helper boundary. All six flags are defined. -/
structure Observation where
  value : Byte
  flags : ConcreteFlags
  deriving DecidableEq, Repr

/-- Install the observation in Silmaril's register state. RIP stays unchanged. -/
def Observation.write (o : Observation) (s : State) : State :=
  { Silmaril.X86.Ext.writeByte s .rcx o.value with flags := o.flags.toFlags }

/-- The only decoded form considered here. No prefixes or memory operands. -/
def form : Silmaril.X86.Ext8.New :=
  .alu .add (.reg (.low .rcx)) (.low .rax)

/-- Shina's `compute_PF` folds the byte in half three times. -/
def shinaParity (r : Byte) : Bool :=
  !(((r.getLsbD 7 ^^ r.getLsbD 3) ^^ (r.getLsbD 5 ^^ r.getLsbD 1)) ^^
    ((r.getLsbD 6 ^^ r.getLsbD 2) ^^ (r.getLsbD 4 ^^ r.getLsbD 0)))

/-- Shina's `alu_compute(ALU_ADD)`, `update_flags_add` and `update_SF_ZF_PF`. -/
def shina (cl al : Byte) : Observation :=
  let r := cl + al
  { value := r, flags := {
      carry := (cl.setWidth 9 + al.setWidth 9).msb
      parity := shinaParity r
      adjust := ((cl.setWidth 4).setWidth 5 + (al.setWidth 4).setWidth 5).msb
      zero := (r.setWidth 9 - 1#9).msb
      sign := r.msb
      overflow := !(cl.msb ^^ al.msb) && (r.msb ^^ cl.msb) } }

/-- Population count on the first `n` low bits for REMS's `pf_spec8`. -/
def countOnes (r : Byte) : Nat → Nat
  | 0 => 0
  | n + 1 => countOnes r n + (r.getLsbD n).toNat

/-- ACL2-derived REMS `gpr_add_spec_1`. The raw unsigned and signed sums
fit in the source's nine bits. Its undefined-flags mask is zero. -/
def rems (cl al : Byte) : Observation :=
  let u := cl.toNat + al.toNat
  let t := cl.toInt + al.toInt
  let r := BitVec.ofNat 8 u
  { value := r, flags := {
      carry := decide (256 ≤ u)
      parity := countOnes r 8 % 2 == 0
      adjust := decide (16 ≤ cl.toNat % 16 + al.toNat % 16)
      zero := r == 0#8
      sign := r.msb
      overflow := decide (t < -128 ∨ 128 ≤ t) } }

/-- Tiny's `update_parity_flag` starts at one and flips for each set bit. -/
def tinyParity (r : Byte) : Nat → Bool
  | 0 => true
  | n + 1 => tinyParity r n ^^ r.getLsbD n

/-- Tiny's `update_aux_carry_flag_add` calls `update_carry_flag_add` on
the low nibbles. This second write to CF preserves the incoming AF. -/
def tiny (cl al : Byte) (incomingAF : Bool) : Observation :=
  let r := cl + al
  let flags : ConcreteFlags := {
    carry := decide (cl.toNat + al.toNat > 255)
    parity := tinyParity r 8
    adjust := incomingAF
    zero := r == 0#8
    sign := r.msb
    overflow := (cl.msb == al.msb) && (r.msb != cl.msb) }
  { value := r, flags := { flags with carry := decide (cl.toNat % 16 + al.toNat % 16 > 15) } }

/-- The two unsigned carries and the incoming AF must all agree. -/
def AgreementDomain (cl al : Byte) (incomingAF : Bool) : Prop :=
  let byteCarry := decide (256 ≤ cl.toNat + al.toNat)
  let nibbleCarry := decide (16 ≤ cl.toNat % 16 + al.toNat % 16)
  byteCarry = nibbleCarry ∧ nibbleCarry = incomingAF

instance (cl al : Byte) (incomingAF : Bool) : Decidable (AgreementDomain cl al incomingAF) := by
  unfold AgreementDomain
  infer_instance

end Silmaril.Machine.X86.SailAdd8
