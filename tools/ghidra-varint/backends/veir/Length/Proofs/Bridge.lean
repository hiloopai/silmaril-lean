module

public import Length.Defs
public import Length.Proofs.Steps
import all Length.Proofs.Steps

/-! Compare the formulas reduced from the two concrete interpreters. Low
writes, mask updates and overflow are accounted for even outside entry paths. -/

namespace GhidraReplay.Length
open Veir Silmaril.Machine.Ghidra Varint

private def sign (w n : Nat) := if (BitVec.ofNat w n).toInt < (0#w).toInt then 1 else 0
private def zero (n : Nat) := if n = 0 then 1 else 0
private def parity (w n : Nat) := zero ((BitVec.ofNat w (n &&& 255)).cpop.toNat &&& 1)
private def takeFlag (old new : Nat) := 0 &&& old ||| 1 &&& new

private def rawShift (r : Regs) : Regs :=
  let y := r.rdi / 128
  { r with rdi := y
           cf := takeFlag r.cf (if (r.rdi / 64 &&& 1) = 0 then 0 else 1)
           of_ := 1 &&& r.of_ ||| 0 &&& sign 64 r.rdi
           sf := takeFlag r.sf (sign 64 y)
           zf := takeFlag r.zf (zero y)
           pf := takeFlag r.pf (parity 64 y) }

private def rawInc (r : Regs) : Regs :=
  let y := r.rax % 2^32
  let z := (r.rax / 2^32 * 2^32 + (y + 1) % 2^32) % 2^32
  { r with rax := z
           cf := if 2^32 ≤ y + 1 then 1 else 0
           of_ := if (BitVec.ofNat 32 y).saddOverflow 1 then 1 else 0
           sf := sign 32 (z % 2^32)
           zf := zero (z % 2^32)
           pf := parity 32 (z % 2^32) }

attribute [local irreducible] BitVec.cpop BitVec.saddOverflow

set_option maxRecDepth 4096 in
private theorem step_shift (pc : Nat) (r : Regs) :
    (Instr.mk pc 4 ops0).step r = .ok (.next (pc + 4) (rawShift r)) := by cases r; rfl

private theorem step_inc (r : Regs) :
    (Instr.mk 16 3 ops16).step r = .ok (.next 19 (rawInc r)) := by cases r; rfl

private theorem bv_word {w} (x : BitVec w) : bv x = word w x.toNat := by
  simp [bv, word]

private theorem keep_new (m : Nat) (p : Bool) :
    bv (keep 1 m p) = word 8 (takeFlag m (if p then 1 else 0)) := by
  cases p <;> simp [keep, f8, takeFlag, word, bv]

private theorem keep_old (m k : Nat) (p : Bool) :
    bv (keep 0 m p) = word 8 (1 &&& m ||| 0 &&& k) := by
  simp [keep, bv, word]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

private theorem sign_bool {w} (x : BitVec w) :
    (if x.slt 0 then 1 else 0) = sign w x.toNat := by
  simp [sign, BitVec.slt_eq_decide]

private theorem zero_bool {w} (x : BitVec w) :
    (if x == 0 then 1 else 0) = zero x.toNat := by
  simp [zero, ← BitVec.toNat_inj]

private theorem parity_bool {w} (x : BitVec w) :
    zero ((x &&& 255).cpop.setWidth 8 &&& 1).toNat = parity w x.toNat := by
  simp [parity, BitVec.toNat_setWidth]

private theorem cf_bool (x : BitVec 64) :
    (if (x >>> 6#64 &&& 1) != 0 then 1 else 0) =
      (if (x.toNat / 64 &&& 1) = 0 then 0 else 1) := by
  simp [BitVec.toNat_eq, Nat.shiftRight_eq_div_pow]
  split <;> split <;> omega

private theorem shifted_encode (r : Regs) (hx : r.rdi < 2^64) :
    shifted r = encode (rawShift r) := by
  let x := BitVec.ofNat 64 r.rdi
  have hx' : x.toNat = r.rdi := Nat.mod_eq_of_lt hx
  have hy : (x >>> 7#64).toNat = r.rdi / 128 := by
    simp [hx', Nat.shiftRight_eq_div_pow]
  unfold shifted
  simp only [keep_new, keep_old r.of_ (sign 64 r.rdi), cf_bool, sign_bool, zero_bool, parity_bool,
    bv_word (x >>> 7#64), show BitVec.ofNat 64 r.rdi = x from rfl, hy, hx']
  rfl

private theorem f8_word (b : Bool) : bv (f8 b) = word 8 (if b then 1 else 0) := by
  cases b <;> rfl

private theorem replaced_eq (a : BitVec 64) :
    replaced a = (a.setWidth 32 + 1).setWidth 64 := by
  simp [replaced]

private theorem carry (y : BitVec 32) :
    (if (y + 1).ult y then 1 else 0) = (if 2^32 ≤ y.toNat + 1 then 1 else 0) := by
  have := y.isLt
  simp [BitVec.ult_eq_decide]
  split <;> split <;> omega

private theorem overflow (y : BitVec 32) :
    ((y ^^^ (y + 1)) &&& (1 ^^^ (y + 1))).slt 0 = y.saddOverflow 1 := by
  change ((y ^^^ (y + 1)) &&& (1 ^^^ (y + 1))).slt 0#32 = _
  rw [BitVec.saddOverflow_eq, BitVec.slt_zero_eq_msb, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  cases y.msb <;> cases (y + 1).msb <;> decide

private theorem increased_encode (r : Regs) :
    increased r = encode (rawInc r) := by
  let a := BitVec.ofNat 64 r.rax
  let y := a.setWidth 32
  let z := (r.rax % 2^32 + 1) % 2^32
  have hy : y.toNat = r.rax % 2^32 := by simp [y, a]
  have hd : (replaced a).toNat = z := by
    rw [replaced_eq, BitVec.toNat_setWidth_of_le (by decide)]
    change (y + 1).toNat = z
    simp [hy, z]
  have hw : ((replaced a).setWidth 32).toNat = z % 2^32 := by
    simp [BitVec.toNat_setWidth, hd]
  have hz : (r.rax / 2^32 * 2^32 + (r.rax % 2^32 + 1) % 2^32) % 2^32 = z := by
    unfold z
    omega
  unfold increased rawInc
  simp only [show BitVec.ofNat 64 r.rax = a from rfl, show a.setWidth 32 = y from rfl,
    bv_word (replaced a), f8_word, overflow, carry, sign_bool, zero_bool, parity_bool,
    hd, hw, hy, hz]
  rw [← hy, BitVec.ofNat_toNat]
  rfl

private theorem fits_shift (r : Regs) (h : Backends.fits r) : Backends.fits (rawShift r) := by
  simp [Backends.fits, modulus, rawShift, takeFlag] at h ⊢
  omega

private theorem fits_inc (r : Regs) (h : Backends.fits r) : Backends.fits (rawInc r) := by
  have flag (p : Prop) [Decidable p] : (if p then 1 else 0) < 256 := by split <;> decide
  simp [Backends.fits, modulus, rawInc, sign, zero, parity, flag] at h ⊢
  omega

/-- Both concrete programs take a step. Include both copies of the shift,
both returns, and alignment instructions, even at unreachable PC 26. -/
public theorem local_step (pc : Nat) (r : Regs) (m : MemoryState)
    (atPC : pc ∈ pcs) (hr : Backends.fits r) :
    ∃ i f, code.find? (·.pc == pc) = some i ∧ i.step r = .ok f ∧ safe f ∧
      block (packet pc).rows r m = some (m, action f) := by
  have hz : r.zf < 256 := hr.2.2.2.2.2.2
  have shiftEq (d : BlockPtr) :
      block (shift d) r m = some (m, .branch (encode (rawShift r)) d) := by
    rw [shifting, shifted_encode _ hr.1]
  simp [pcs] at atPC
  rcases atPC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0, 4, ops0⟩, _, rfl, step_shift 0 r, ⟨by decide, fits_shift r hr⟩, shiftEq _⟩
  · let t := { r with rax := 1 }
    have ht : Backends.fits t := ⟨hr.1, by change 1 < modulus 8; decide, hr.2.2⟩
    exact ⟨⟨4, 5, ops4⟩, .next 9 t, rfl, rfl, ⟨by decide, ht⟩, one r m⟩
  · let d := if r.zf = 0 then 11 else 32
    have hd : d ∈ pcs := by unfold d; split <;> decide
    exact ⟨⟨9, 2, ops9⟩, .next d r, rfl, rfl, ⟨hd, hr⟩, test9 r m hz⟩
  · exact ⟨⟨11, 5, ops11⟩, .next 16 r, rfl, rfl, ⟨by decide, hr⟩, pad r m _⟩
  · have inc := increment r m
    rw [increased_encode] at inc
    exact ⟨⟨16, 3, ops16⟩, _, rfl, step_inc r, ⟨by decide, fits_inc r hr⟩, inc⟩
  · exact ⟨⟨19, 4, ops0⟩, _, rfl, step_shift 19 r, ⟨by decide, fits_shift r hr⟩, shiftEq _⟩
  · let d := if r.zf ^^^ 1 = 0 then 25 else 16
    have hd : d ∈ pcs := by unfold d; split <;> decide
    exact ⟨⟨23, 2, ops23⟩, .next d r, rfl, rfl, ⟨hd, hr⟩, test23 r m hz⟩
  · exact ⟨⟨25, 1, ops25⟩, .done r, rfl, rfl, hr, returns r m⟩
  · exact ⟨⟨26, 6, ops11⟩, .next 32 r, rfl, rfl, ⟨by decide, hr⟩, pad r m _⟩
  · exact ⟨⟨32, 1, ops25⟩, .done r, rfl, rfl, hr, returns r m⟩

end GhidraReplay.Length
