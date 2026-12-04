module

public import Silmaril.Prelude.NTree.BoundedDefs

/-! # Theorems for dependent size-indexed and bounded n-ary storage

Proves the forget/construction laws, extensionality, and correctness theorems for
`NTokensOf`, `NBytesOf`, and `NTokensBounded`.

All proofs are inline (they fit in three lines or fewer each).
-/

@[expose] public section
namespace Silmaril

universe u
variable {τ : Type u} {n : Nat}

/-! ## NTokensOf laws -/

namespace NTokensOf

/-- `mk'` agrees with `mk` for the natural index. -/
theorem mk'_eq_mk (t : NTokens τ) (hwf : t.wf = true) :
    mk' t hwf = mk t hwf rfl := rfl

/-- `forget` is a left inverse of `mk`. -/
@[simp] theorem forget_eq_val (x : NTokensOf τ n) : x.forget = x.val := rfl

/-- `toList` agrees with `val.toList`. -/
@[simp] theorem toList_eq_val (x : NTokensOf τ n) : x.toList = x.val.toList := rfl

/-- `get?` agrees with `val.get?`. -/
@[simp] theorem get?_eq_val (x : NTokensOf τ n) (k : Nat) :
    x.get? k = x.val.get? k := rfl

/-- Index `n` equals the actual token count of `val`. -/
theorem index_eq_tokenCount (x : NTokensOf τ n) : n = x.val.tokenCount :=
  x.count_ok.symm

/-- `empty` has denotation `[]`. -/
@[simp] theorem toList_empty : (NTokensOf.empty (τ := τ)).toList = [] := rfl

/-- `singleton` has denotation `[tok]`. -/
@[simp] theorem toList_singleton (tok : τ) :
    (NTokensOf.singleton tok).toList = [tok] := rfl

/-- `get?` on `empty` returns `none`. -/
@[simp] theorem get?_empty (k : Nat) : (NTokensOf.empty (τ := τ)).get? k = none :=
  get?_none_of_ge _ (Nat.zero_le _)

/-- `get?` on `singleton` at 0 returns the token. -/
@[simp] theorem get?_singleton_zero (tok : τ) :
    (NTokensOf.singleton tok).get? 0 = some tok := rfl

/-- `get?` on `singleton` at any k ≥ 1 returns none. -/
theorem get?_singleton_ge (tok : τ) {k : Nat} (hk : 1 ≤ k) :
    (NTokensOf.singleton tok).get? k = none :=
  get?_none_of_ge _ hk

end NTokensOf

/-! ## NBytesOf laws -/

namespace NBytesOf

/-- `mk'` agrees with `mk` for the natural index. -/
theorem mk'_eq_mk (t : NBytes) (hwf : t.wf = true) :
    mk' t hwf = mk t hwf rfl := rfl

/-- `forget` is a left inverse of `mk`. -/
@[simp] theorem forget_eq_val (x : NBytesOf n) : x.forget = x.val := rfl

/-- `toList` agrees with `val.toList`. -/
@[simp] theorem toList_eq_val (x : NBytesOf n) : x.toList = x.val.toList := rfl

/-- `get?` agrees with `val.get?`. -/
@[simp] theorem get?_eq_val (x : NBytesOf n) (b : Nat) :
    x.get? b = x.val.get? b := rfl

/-- Index `n` equals the actual byte length of `val`. -/
theorem index_eq_byteLen (x : NBytesOf n) : n = x.val.byteLen :=
  x.len_ok.symm

/-- `empty` has denotation `[]`. -/
@[simp] theorem toList_empty : (NBytesOf.empty).toList = [] := rfl

/-- `packed` has denotation `leafBytes (NBytes.rawPayload n val)`. -/
theorem toList_packed (n val : Nat) :
    (packed n val).toList = NBytes.leafBytes (NBytes.rawPayload n val) := rfl

/-- `get?` on `empty` returns `none`. -/
@[simp] theorem get?_empty (b : Nat) : NBytesOf.empty.get? b = none :=
  get?_none_of_ge _ (Nat.zero_le _)

/-- `packed n val` at byte `b < n` returns the `b`-th byte. -/
theorem get?_packed_in {n val b : Nat} (hb : b < n) :
    (packed n val).get? b = some (val / 256 ^ b % 256) :=
  packed_get? n val b hb

/-- `packed n val` at byte `b ≥ n` returns `none`. -/
theorem get?_packed_out {n val b : Nat} (hb : n ≤ b) :
    (packed n val).get? b = none :=
  get?_none_of_ge _ hb

end NBytesOf

/-! ## NTokensBounded laws -/

namespace NTokensBounded

/-- `forget` returns the underlying tree. -/
@[simp] theorem forget_val (x : NTokensBounded τ n) : x.forget = x.val := rfl

/-- `count` equals `val.tokenCount`. -/
@[simp] theorem count_val (x : NTokensBounded τ n) : x.count = x.val.tokenCount := rfl

/-- Bound inequality: `count ≤ n`. -/
theorem count_le_n (x : NTokensBounded τ n) : x.count ≤ n := x.count_le

/-- `ofExact` preserves the underlying tree. -/
@[simp] theorem ofExact_val (x : NTokensOf τ n) : (ofExact x).val = x.val := rfl

/-- `toExact` extracts an exact-sized tree with the actual count. -/
theorem toExact_count (x : NTokensBounded τ n) : (x.toExact).val.tokenCount = x.count := rfl

/-- Roundtrip: `toExact . ofExact` has the right type. -/
theorem toExact_ofExact_index (x : NTokensOf τ n) :
    (ofExact x).toExact.val.tokenCount = n :=
  x.count_ok

end NTokensBounded

end Silmaril
