module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Short.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Run

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

set_option maxRecDepth 4096

-- Signed byte tests at PCs 284 and 299, followed by BOOL_NEGATE.
private theorem signed_branch (a : Nat) (h : a < 256) (yes no : Nat) :
    (if Unary.BOOL_NEGATE.eval 1 1 (Binary.INT_SLESS.eval 1 (a &&& a) 0) = 0 then no else yes) =
      (if a < 128 then yes else no) := by
  have neg : (BitVec.ofNat 8 a).toInt < 0 ↔ 128 ≤ a := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    split <;> omega
  rw [Nat.and_self]
  change (if (if (if (BitVec.ofNat 8 a).toInt < 0 then 1 else 0) = 0 then 1 else 0) = 0
    then no else yes) = _
  simp only [neg]
  split <;> simp <;> omega

private theorem sext_short (a k : Nat) (h : a < 128) : Unary.INT_SEXT.eval k 1 a = a := by
  simp [Unary.eval, modulus, h]

private theorem sext_byte (a : Nat) (h : a < 256) : Unary.INT_SEXT.eval 8 1 a % 256 = a := by
  simp [Unary.eval, modulus]
  split <;> omega

private theorem read_first (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 1) 272 r s = (do
      let (a, t) ← load l s r.rdi
      execute code l n 276 { r with rax := Unary.INT_SEXT.eval 8 1 a } t) :=
  bind_assoc (load l s r.rdi) _ _

private def testedFirst (r : Regs) : Regs :=
  after ops284 { r with rcx := r.rsi, rdx := 1 }

private theorem test_first (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 4) 276 r s =
      execute code l n (if r.rax % 256 < 128 then 543 else 292) (testedFirst r) s := by
  change execute code l n
    (if Unary.BOOL_NEGATE.eval 1 1
      (Binary.INT_SLESS.eval 1 (r.rax % 256 &&& r.rax % 256) 0) = 0 then 292 else 543)
      (testedFirst r) s = _
  rw [signed_branch _ (by omega)]

private theorem read_second (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 1) 292 r s = (do
      let (b, t) ← load l s ((r.rdi + 1) % modulus 8)
      let d := replaceLow32 r.rdx (Unary.INT_SEXT.eval 4 1 b) % modulus 4
      execute code l n 296 { r with rdx := d } t) :=
  bind_assoc (load l s ((r.rdi + 1) % modulus 8)) _ _

private theorem first_byte (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 1) 296 r s = execute code l n 299 { r with rax := r.rax % 256 } s := by
  rw [execute]
  change execute code l n 299
    { r with rax := replaceLow32 r.rax (r.rax % 256) % modulus 4 } s = _
  have eq : replaceLow32 r.rax (r.rax % 256) % modulus 4 = r.rax % 256 := by
    simp [replaceLow32, modulus]
    omega
  rw [eq]

private theorem test_second (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 2) 299 r s =
      execute code l n (if r.rdx % 256 < 128 then 552 else 307) (after ops299 r) s := by
  change execute code l n
    (if Unary.BOOL_NEGATE.eval 1 1
      (Binary.INT_SLESS.eval 1 (r.rdx % 256 &&& r.rdx % 256) 0) = 0 then 307 else 552)
      (after ops299 r) s = _
  rw [signed_branch _ (by omega)]

private def merged (r : Regs) : Regs :=
  { after ops560 (after ops555 (after ops400 r)) with rdx := 2 }

private theorem shift (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 1) 552 r s = execute code l n 555 (after ops400 r) s := by
  rw [execute]
  rfl

private theorem mask (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 1) 555 r s = execute code l n 560 (after ops555 r) s := by
  rw [execute]
  rfl

private theorem combine (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 2) 560 r s =
      execute code l n 567 { after ops560 r with rdx := 2 } s := by
  rw [execute]
  rfl

private theorem write_one (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 3) 543 r s = (do
      let t ← store l s r.rcx 8 r.rax
      return (after ops116 r, t)) :=
  bind_assoc (store l s r.rcx 8 r.rax) _ _

private theorem write_two (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 3) 567 r s = (do
      let t ← store l s r.rcx 8 r.rax
      return (after ops116 r, t)) :=
  bind_assoc (store l s r.rcx 8 r.rax) _ _

private theorem merge (l : Layout) (s : State) (r : Regs) (n : Nat) :
    execute code l (n + 4) 552 r s = execute code l n 567 (merged r) s := by
  rw [shift l s r (n + 3), mask l s _ (n + 2), combine l s _ n]
  rfl

private theorem replace_mod (x y : Nat) : replaceLow32 x y % modulus 4 = y % modulus 4 := by
  simp [replaceLow32, modulus]

private theorem shifted (r : Regs) (h : r.rax < 256) :
    (after ops400 r).rax = r.rax * 128 := by
  change replaceLow32 r.rax ((r.rax % modulus 4) * 128 % modulus 4) % modulus 4 = _
  rw [replace_mod]
  simp [modulus]
  omega

private theorem masked (r : Regs) (h : r.rax < 32768) :
    (after ops555 r).rax = r.rax &&& 0x3f80 := by
  change replaceLow32 r.rax (r.rax % modulus 4 &&& 0x3f80) % modulus 4 = _
  rw [replace_mod, Nat.mod_eq_of_lt (show r.rax < modulus 4 by simp [modulus]; omega)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

private theorem combined (r : Regs) (ha : r.rax < 16384) (hb : r.rdx < 128) :
    (after ops560 r).rax = r.rax ||| r.rdx := by
  change replaceLow32 r.rax (r.rax % modulus 4 ||| r.rdx % modulus 4) % modulus 4 = _
  have a : r.rax < modulus 4 := by simp [modulus]; omega
  have b : r.rdx < modulus 4 := by simp [modulus]; omega
  rw [replace_mod, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 32) a b)

private theorem decode_pair (a b : Nat) (h : b < 128) :
    ((a * 128) &&& 0x3f80) ||| b = a % 128 * 128 + b := by
  change (a * 2^7 &&& (2^7 - 1) * 2^7) ||| b = a % 2^7 * 2^7 + b
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt (i := 7) h]

private theorem merged_eq (r : Regs) (ha : 128 ≤ r.rax) (ha' : r.rax < 256) (hb : r.rdx < 128) :
    (merged r).rax = (r.rax - 128) * 128 + r.rdx := by
  let u := after ops400 r
  let v := after ops555 u
  have shiftVal : u.rax = r.rax * 128 := shifted r ha'
  have maskVal : v.rax = u.rax &&& 0x3f80 := masked u (by rw [shiftVal]; omega)
  have maskLt : v.rax < 16384 := by
    rw [maskVal]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have preserved : v.rdx = r.rdx := by cases r; rfl
  change (after ops560 v).rax = _
  rw [combined v maskLt (by rw [preserved]; exact hb), preserved, maskVal, shiftVal, decode_pair _ _ hb]
  omega

private def observe (p : Except Fault (Regs × State)) : Except Fault (UInt64 × State) := do
  let (r, t) ← p
  return (returned .get r, t)

private theorem observe_store (l : Layout) (s : State) (r : Regs) (h : r.rdx < 128) :
    observe (do
      let t ← store l s r.rcx 8 r.rax
      return (after ops116 r, t)) = (do
      let t ← store l s r.rcx 8 r.rax
      return (r.rdx.toUInt64, t)) := by
  have ret : returned .get (after ops116 r) = r.rdx.toUInt64 := by
    change (replaceLow32 r.rax (r.rdx % modulus 4) % modulus 4 % 256).toUInt64 = _
    rw [replace_mod]
    simp [modulus, Nat.mod_eq_of_lt (show r.rdx < 4294967296 by omega),
      Nat.mod_eq_of_lt (show r.rdx < 256 by omega)]
  simp only [observe, bind_assoc, pure_bind, ret]

private theorem finish_pair (l : Layout) (s : State) (r : Regs) (n : Nat)
    (ha : 128 ≤ r.rax) (ha' : r.rax < 256) (hb : r.rdx < 128) :
    observe (execute code l (n + 9) 299 r s) = (do
      let t ← store l s r.rcx 8 ((r.rax - 128) * 128 + r.rdx)
      return (2, t)) := by
  rw [test_second l s r (n + 7), ite_eq_left (show r.rdx % 256 < 128 by omega)]
  let u := after ops299 r
  let q := merged u
  have value : q.rax = (r.rax - 128) * 128 + r.rdx := merged_eq u ha ha' hb
  have dest : q.rcx = r.rcx := by cases r; rfl
  have count : q.rdx = 2 := rfl
  rw [merge l s u (n + 3), write_two l s q n, observe_store l s q (by rw [count]; decide)]
  rw [value, dest, count]
  rfl

private theorem continue_pair (l : Layout) (s t : State) (a n : Nat) (r : Regs)
    (valid : l.valid) (hs : shortInput s l)
    (ha : load l s l.buffer = .ok (a, t)) (large : ¬ a < 128)
    (source : r.rdi = l.buffer) (dest : r.rcx = l.result) (low : r.rax % 256 = a) :
    observe (execute code l (n + 11) 292 r t) = (do
      let (b, u) ← load l t (l.buffer + 1)
      let v ← store l u l.result 8 ((a - 128) * 128 + b)
      return (2, v)) := by
  have addr : (r.rdi + 1) % modulus 8 = l.buffer + 1 := by
    simp [Layout.valid] at valid
    simp [modulus]
    omega
  rw [read_second l t r (n + 10), addr]
  cases hb : load l t (l.buffer + 1) with
  | error e => rfl
  | ok pair =>
    obtain ⟨b, u⟩ := pair
    have small := second_small hs ha large hb
    have d : replaceLow32 r.rdx (Unary.INT_SEXT.eval 4 1 b) % modulus 4 = b := by
      rw [replace_mod, sext_short b 4 small]
      exact Nat.mod_eq_of_lt (by simp [modulus]; omega)
    rw [show Except.ok (ε := Fault) (b, u) = pure (b, u) from rfl]
    simp only [pure_bind]
    rw [d, first_byte l u _ (n + 9)]
    change observe (execute code l (n + 9) 299 { r with rdx := b, rax := r.rax % 256 } u) = _
    rw [low, finish_pair l u _ n (show 128 ≤ a by omega) (load_ok ha).1 small]
    rw [dest]

public theorem invoke_get (s : State) (l : Layout) (hs : shortInput s l)
    (fuel : Nat) (enough : 16 ≤ fuel) :
    invoke code .get l 0 s fuel = getSpec s l := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 16 := ⟨fuel - 16, by omega⟩
  unfold invoke getSpec
  by_cases valid : l.valid
  · simp only [valid, ↓reduceIte]
    change observe (execute code l (n + 16) 272 (initial .get l 0) s) = _
    rw [read_first l s _ (n + 15)]
    rw [show load l s (initial .get l 0).rdi = load l s l.buffer from rfl]
    cases ha : load l s l.buffer with
    | error e => rfl
    | ok pair =>
      obtain ⟨a, t⟩ := pair
      rw [show Except.ok (ε := Fault) (a, t) = pure (a, t) from rfl]
      simp only [pure_bind]
      let r := { initial .get l 0 with rax := Unary.INT_SEXT.eval 8 1 a }
      let q := testedFirst r
      have low : r.rax % 256 = a := sext_byte a (load_ok ha).1
      have dest : q.rcx = l.result := by rfl
      rw [test_first l t r (n + 11), low]
      by_cases small : a < 128
      · simp only [small, ↓reduceIte]
        have value : q.rax = a := sext_short a 8 small
        have count : q.rdx = 1 := rfl
        rw [write_one l t q (n + 8), observe_store l t q (by rw [count]; decide), value, count, dest]
        rfl
      · simp only [small, ↓reduceIte]
        exact continue_pair l s t a n q valid hs ha small rfl dest low
  · simp [valid]
    rfl

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
