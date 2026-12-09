module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Short.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Run

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

/-- Unsigned "below or equal" via carry and zero of a wrapped subtraction. -/
private theorem target (x k yes no : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    (if Binary.BOOL_OR.eval 1 (Binary.INT_LESS.eval 8 x k)
      (Binary.INT_EQUAL.eval 8 (Binary.INT_SUB.eval 8 x k) 0) = 0 then no else yes) =
      (if x < k + 1 then yes else no) := by
  have wrap : (x + modulus 8 - k) % modulus 8 = 0 ↔ x = k := by
    unfold modulus
    omega
  simp [Binary.eval, wrap]
  split <;> split <;> omega

section

-- Keep the flag evaluations folded until the packets reduce to the expression in target.
attribute [local irreducible] Binary.eval

private theorem guardOne (r : Regs) (hx : r.rsi < 2^64) (s : State) (l : Layout) (n : Nat) :
    execute code l (n + 2) 192 r s =
      execute code l n (if r.rsi < 128 then 248 else 198) (after ops192 r) s := by
  rw [← target r.rsi 127 248 198 hx (by decide)]
  rfl

private theorem guardTwo (r : Regs) (hx : r.rsi < 2^64) (s : State) (l : Layout) (n : Nat) :
    execute code l (n + 2) 198 r s =
      execute code l n (if r.rsi < 16384 then 216 else 207) (after ops198 r) s := by
  rw [← target r.rsi 16383 216 207 hx (by decide)]
  rfl

end

-- Bind associativity passes the first store fault through unchanged and threads
-- the full updated caller state into the remaining instructions on success.
private theorem putOne (r : Regs) (s : State) (l : Layout) (n : Nat) :
    execute code l (n + 3) 248 r s = do
      let t ← store l s r.rdi 1 (r.rsi % 256)
      return ({ r with rax := 1 }, t) := by
  exact bind_assoc (store l s r.rdi 1 (r.rsi % 256)) _ _

/-- Copy RSI into RAX, extract the low digit in ESI, then shift RAX. -/
private def splitDigits (r : Regs) : Regs := after ops222 (after ops219 (after ops216 r))

private theorem low (r : Regs) : (splitDigits r).rsi % 256 = r.rsi % 128 := by
  change (replaceLow32 r.rsi (r.rsi % modulus 4 &&& 127)) % modulus 4 % 256 = _
  have h (a : Nat) : a &&& 127 = a % 128 := Nat.and_two_pow_sub_one_eq_mod a 7
  rw [h]
  unfold replaceLow32 modulus
  omega

private theorem high (r : Regs) : (splitDigits r).rax = r.rsi / 128 := by rfl

private theorem firstStore (r : Regs) (s : State) (l : Layout) (n : Nat) :
    execute code l (n + 4) 216 r s = (do
      let t ← store l s ((r.rdi + 1) % modulus 8) 1 ((splitDigits r).rsi % 256)
      execute code l n 230 (splitDigits r) t) := by
  cases r
  exact bind_assoc (store l s _ 1 _) _ _

/-- The OR uses a sign-extended immediate, but only AL is stored. -/
private theorem cont (r : Regs) (hx : r.rax < 128) :
    (after ops230 r).rax % 256 = 128 + r.rax := by
  change (replaceLow32 r.rax (r.rax % modulus 4 ||| 0xffffff80)) % modulus 4 % 256 = _
  have hlo : (r.rax ||| 0xffffff80) % 256 = r.rax % 256 ||| 128 := Nat.or_mod_two_pow (n := 8)
  have bit : r.rax ||| 128 = r.rax + 128 := Nat.or_two_pow_eq_add_of_lt (n := 7) hx
  rw [show r.rax % modulus 4 = r.rax from Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))]
  unfold replaceLow32 modulus
  rw [show r.rax % 256 = r.rax by omega, bit] at hlo
  omega

private theorem secondStore (r : Regs) (s : State) (l : Layout) (n : Nat) :
    execute code l (n + 4) 230 r s = do
      let t ← store l s r.rdi 1 ((after ops230 r).rax % 256)
      return ({ after ops230 r with rax := 2 }, t) := by
  cases r
  exact bind_assoc (store l s _ 1 _) _ _

public theorem invoke_put (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384)
    (fuel : Nat) (enough : 12 ≤ fuel) :
    invoke code .put l x s fuel = putSpec x s l := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 12 := ⟨fuel - 12, by omega⟩
  unfold invoke putSpec
  by_cases valid : l.valid
  case neg =>
    simp only [valid]
    rfl
  simp only [valid, ↓reduceIte]
  let r := initial .put l x
  let q := after ops192 r
  have start : execute code l (n + 12) Entry.put.pc (initial .put l x) s =
      execute code l (n + 10) (if x.toNat < 128 then 248 else 198) q s :=
    guardOne r x.toNat_lt s l (n + 10)
  rw [start]
  by_cases one : x.toNat < 128
  · simp only [one, ↓reduceIte]
    rw [putOne q s l (n + 7), bind_assoc]
    have byte : q.rsi % 256 = x.toNat := Nat.mod_eq_of_lt (Nat.lt_trans one (by decide))
    rw [byte]
    rfl
  · simp only [one, ↓reduceIte]
    let p := after ops198 q
    have branch := guardTwo q x.toNat_lt s l (n + 8)
    change execute code l (n + 10) 198 q s =
      execute code l (n + 8) (if x.toNat < 16384 then 216 else 207) p s at branch
    rw [branch, ite_eq_left hx]
    rw [firstStore p s l (n + 4), low]
    have addr : (p.rdi + 1) % modulus 8 = l.buffer + 1 := by
      change (l.buffer + 1) % (2^64) = l.buffer + 1
      simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
      omega
    rw [addr, bind_assoc]
    have hquot : (splitDigits p).rax < 128 := by
      rw [high]
      change x.toNat / 128 < 128
      omega
    simp only [secondStore, cont _ hquot, high, bind_assoc]
    rfl

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
