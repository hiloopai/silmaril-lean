module

public import Silmaril.Prelude.NTokens.Thms
public import Silmaril.Prelude.NBytes.Thms

/-! # Dependent size-indexed and bounded n-ary storage

This module provides **size-indexed subtypes** of `NTokens` and `NBytes`:

* `NTokensOf τ n` — a well-formed `NTokens τ` tree whose token count is exactly `n`.
* `NBytesOf n`    — a well-formed `NBytes` tree whose byte length is exactly `n`.

Both types carry their measure as a type index, so the index is always correct by
construction.

## Construction and forgetting

| Operation              | Type                                | Description                           |
|------------------------|-------------------------------------|---------------------------------------|
| `NTokensOf.mk`         | `(val : NTokens τ) → val.wf = true → val.tokenCount = n → NTokensOf τ n` | Structure constructor |
| `NTokensOf.val`        | `NTokensOf τ n → NTokens τ`        | Forget the index (keep the tree)      |
| `NTokensOf.wf_ok`      | `(x : NTokensOf τ n) → x.val.wf = true` | Extract the wf proof              |
| `NTokensOf.count_ok`   | `(x : NTokensOf τ n) → x.val.tokenCount = n` | Extract the count proof        |
| `NTokensOf.mk'`        | `(t : NTokens τ) → t.wf = true → NTokensOf τ t.tokenCount` | Auto-index smart constructor |
| `NBytesOf.mk`          | `(val : NBytes) → val.wf = true → val.byteLen = n → NBytesOf n` | Structure constructor |
| `NBytesOf.val`         | `NBytesOf n → NBytes`               | Forget the index                      |

## Forget/construction laws

* `NTokensOf.val_mk`    — `(⟨t, h, hn⟩ : NTokensOf τ n).val = t`
* `NTokensOf.mk_val`    — `⟨x.val, x.wf_ok, x.count_ok⟩ = x`
* `NTokensOf.ext`       — `a.val = b.val → a = b`
* Analogues for `NBytesOf`.

## Bounded forms

* `NTokensBounded τ n` — a well-formed `NTokens τ` tree with `tokenCount ≤ n`.
  Equivalent to `∃ k ≤ n, NTokensOf τ k`.

## Packed NBytes

`NBytes` leaves store `NBytes.Payload` where its `bytes` field encodes `length` bytes in
little-endian order.  The packing laws (proved in `Thms`) state:
* `NBytes.leafBytes_length` — `(leafBytes (NBytes.rawPayload len val)).length = len`  (already in core)
* `NBytes.get?_eq_leafGet` — single-leaf byte lookup matches `val / 256^b % 256`  (already in core)

This module exposes a compatibility constructor `NBytesOf.packed` that builds an `NBytesOf n`
from a packed `(n, val)` leaf, with the index immediately visible.  Once session `2b05af7c`
lands a named packed-leaf type, `NBytesOf.packed` will wrap that exact constructor.
-/

@[expose] public section
namespace Silmaril


universe u
variable {τ : Type u} {n : Nat}

/-! ## NTokensOf: size-indexed token tree -/

/-- A well-formed `NTokens τ` tree whose token count is exactly `n`.
    The structure auto-generates `NTokensOf.mk`; use it directly. -/
structure NTokensOf (τ : Type u) (n : Nat) where
  /-- The underlying tree. -/
  val : NTokens τ
  /-- The tree is well-formed. -/
  wf_ok : val.wf = true
  /-- The cached token count equals the index. -/
  count_ok : val.tokenCount = n

namespace NTokensOf

/-- Construct directly from the tree, deriving the count index from the tree.
    This is a smart constructor that avoids supplying `n` explicitly. -/
@[inline] def mk' (t : NTokens τ) (hwf : t.wf = true) : NTokensOf τ t.tokenCount :=
  ⟨t, hwf, rfl⟩

/-- Forget the index: get the underlying well-formed tree. -/
@[inline] def forget (x : NTokensOf τ n) : NTokens τ := x.val

/-- The denotation (in-order token list). -/
@[inline] def toList (x : NTokensOf τ n) : List τ := x.val.toList

/-- Look up the token at index `k`. -/
@[inline] def get? (x : NTokensOf τ n) (k : Nat) : Option τ := x.val.get? k

/-- The empty size-indexed tree (n = 0). -/
def empty : NTokensOf τ 0 := ⟨NTokens.empty, rfl, rfl⟩

/-- A single-token tree (n = 1). -/
def singleton (tok : τ) : NTokensOf τ 1 := ⟨NTokens.singleton tok, rfl, rfl⟩

/-! ## Forget/construction laws -/

/-- `val_mk`: forgetting recovers the original tree. -/
@[simp] theorem val_mk (t : NTokens τ) (hwf : t.wf = true) (hn : t.tokenCount = n) :
    (NTokensOf.mk t hwf hn).val = t := rfl

/-- `mk_val`: re-wrapping a size-indexed tree is the identity. -/
theorem mk_val (x : NTokensOf τ n) :
    NTokensOf.mk x.val x.wf_ok x.count_ok = x := by
  cases x; rfl

/-- Extensionality: equal underlying trees give equal size-indexed trees.
    Uses Lean 4's kernel proof irrelevance for the `Prop` fields. -/
theorem ext {a b : NTokensOf τ n} (h : a.val = b.val) : a = b := by
  obtain ⟨va, hwfa, hna⟩ := a; obtain ⟨vb, hwfb, hnb⟩ := b
  simp only at h; subst h
  rfl

/-- `forget_mk`: forget is the left inverse of construction. -/
@[simp] theorem forget_mk (t : NTokens τ) (hwf : t.wf = true) (hn : t.tokenCount = n) :
    (NTokensOf.mk t hwf hn).forget = t := rfl

/-- `mk'` builds a tree indexed by its natural count. -/
theorem mk'_eq_mk' (t : NTokens τ) (hwf : t.wf = true) :
    (mk' t hwf).val = t := rfl

/-- The denotation has length `n`. -/
theorem toList_length (x : NTokensOf τ n) : x.toList.length = n :=
  (NTokens.toList_length x.wf_ok).trans x.count_ok

/-- Routing is correct: `get? k = toList[k]?`. -/
theorem get?_spec (x : NTokensOf τ n) (k : Nat) : x.get? k = x.toList[k]? :=
  NTokens.get?_spec x.wf_ok k

/-- Miss beyond the index. -/
theorem get?_none_of_ge (x : NTokensOf τ n) {k : Nat} (hk : n ≤ k) :
    x.get? k = none := by
  rw [get?_spec]; apply List.getElem?_eq_none
  rw [toList_length]; exact hk

end NTokensOf

/-! ## NBytesOf: size-indexed byte tree -/

/-- A well-formed `NBytes` tree whose byte length is exactly `n`.
    The structure auto-generates `NBytesOf.mk`; use it directly. -/
structure NBytesOf (n : Nat) where
  /-- The underlying tree. -/
  val : NBytes
  /-- The tree is well-formed. -/
  wf_ok : val.wf = true
  /-- The cached byte length equals the index. -/
  len_ok : val.byteLen = n

namespace NBytesOf

/-- Construct directly from the tree, deriving the length index from the tree. -/
@[inline] def mk' (t : NBytes) (hwf : t.wf = true) : NBytesOf t.byteLen :=
  ⟨t, hwf, rfl⟩

/-- Forget the index: get the underlying well-formed tree. -/
@[inline] def forget (x : NBytesOf n) : NBytes := x.val

/-- The denotation (in-order byte list). -/
@[inline] def toList (x : NBytesOf n) : List Nat := x.val.toList

/-- Look up the byte at offset `b`. -/
@[inline] def get? (x : NBytesOf n) (b : Nat) : Option Nat := x.val.get? b

/-- The empty size-indexed byte tree (n = 0). -/
def empty : NBytesOf 0 := ⟨NBytes.empty, rfl, rfl⟩

/-- A packed leaf: `(n, val)` stores `n` bytes in little-endian order.
    Compatibility constructor; will wrap the named packed-leaf type once it lands. -/
def packed (n : Nat) (val : Nat) : NBytesOf n :=
  ⟨NTree.leaf (NBytes.rawPayload n val), rfl, rfl⟩

/-! ## Forget/construction laws -/

@[simp] theorem val_mk (t : NBytes) (hwf : t.wf = true) (hn : t.byteLen = n) :
    (NBytesOf.mk t hwf hn).val = t := rfl

theorem mk_val (x : NBytesOf n) :
    NBytesOf.mk x.val x.wf_ok x.len_ok = x := by
  cases x; rfl

/-- Extensionality: equal underlying trees give equal size-indexed byte trees.
    Uses Lean 4's kernel proof irrelevance for the `Prop` fields. -/
theorem ext {a b : NBytesOf n} (h : a.val = b.val) : a = b := by
  obtain ⟨va, hwfa, hna⟩ := a; obtain ⟨vb, hwfb, hnb⟩ := b
  simp only at h; subst h
  rfl

@[simp] theorem forget_mk (t : NBytes) (hwf : t.wf = true) (hn : t.byteLen = n) :
    (NBytesOf.mk t hwf hn).forget = t := rfl

/-- The denotation has length `n`. -/
theorem toList_length (x : NBytesOf n) : x.toList.length = n :=
  (NBytes.toList_length x.wf_ok).trans x.len_ok

/-- Routing is correct: `get? b = toList[b]?`. -/
theorem get?_spec (x : NBytesOf n) (b : Nat) : x.get? b = x.toList[b]? :=
  NBytes.get?_spec x.wf_ok b

/-- Miss beyond the index. -/
theorem get?_none_of_ge (x : NBytesOf n) {b : Nat} (hb : n ≤ b) :
    x.get? b = none := by
  rw [get?_spec]; apply List.getElem?_eq_none
  rw [toList_length]; exact hb

/-- Packed NBytes: the byte at position `b < n` in a packed leaf is `val / 256^b % 256`. -/
theorem packed_get? (n val b : Nat) (hb : b < n) :
    (packed n val).get? b = some (val / 256 ^ b % 256) := by
  show NBytes.leafGet b (NBytes.rawPayload n val) = some (val / 256 ^ b % 256)
  change (if b < n then
    some ((PackedNat.ofNatWrap val : PackedNat (8 * n)).getByte b).toNat else none) = _
  simp only [hb, ↓reduceIte]
  congr 1
  have hlist : (PackedNat.ofNatWrap val : PackedNat (8 * n)).toListLE = KBytes.unpack n val := by
    unfold PackedNat.toListLE
    rw [show (8 * n) / 8 = n by omega, PackedNat.val_ofNatWrap]
    have hpow : (2 : Nat) ^ (8 * n) = 256 ^ n := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [hpow, Base256.unpack_mod_pow]
  have hi8 : b < (8 * n) / 8 := by omega
  have hleft := PackedNat.getElem?_toListLE
    (PackedNat.ofNatWrap val : PackedNat (8 * n)) hi8
  have hlistopt := congrArg (fun xs : List UInt8 => xs[b]?) hlist
  rw [hleft, Base256.getElem?_unpack n val b hb] at hlistopt
  have hu : (PackedNat.ofNatWrap val : PackedNat (8 * n)).getByte b = Base256.digit val b :=
    Option.some.inj hlistopt
  have hnat := congrArg UInt8.toNat hu
  simpa [Base256.digit] using hnat

end NBytesOf

/-! ## NTokensBounded: bounded token tree -/

/-- A well-formed `NTokens τ` tree with `tokenCount ≤ n`.
    Equivalent to `∃ k ≤ n, NTokensOf τ k`. -/
structure NTokensBounded (τ : Type u) (n : Nat) where
  /-- The underlying tree. -/
  val : NTokens τ
  /-- The tree is well-formed. -/
  wf_ok : val.wf = true
  /-- The cached token count is bounded by `n`. -/
  count_le : val.tokenCount ≤ n

namespace NTokensBounded

/-- Forget the bound: get the underlying well-formed tree. -/
@[inline] def forget (x : NTokensBounded τ n) : NTokens τ := x.val

/-- The exact count. -/
@[inline] def count (x : NTokensBounded τ n) : Nat := x.val.tokenCount

/-- Promote a size-indexed tree to a bounded tree with the same bound. -/
def ofExact (x : NTokensOf τ n) : NTokensBounded τ n :=
  ⟨x.val, x.wf_ok, Nat.le_of_eq x.count_ok⟩

/-- Weaken the bound: if `m ≤ n`, then `NTokensBounded τ m → NTokensBounded τ n`. -/
def weaken {m n : Nat} (h : m ≤ n) (x : NTokensBounded τ m) : NTokensBounded τ n :=
  ⟨x.val, x.wf_ok, Nat.le_trans x.count_le h⟩

/-- Extract the exact-sized subtype. -/
def toExact (x : NTokensBounded τ n) : NTokensOf τ x.count :=
  ⟨x.val, x.wf_ok, rfl⟩

/-- Forget/construction: `ofExact` followed by `toExact` preserves the tree. -/
theorem toExact_ofExact (x : NTokensOf τ n) :
    (ofExact x).toExact = NTokensOf.mk' x.val x.wf_ok := rfl

end NTokensBounded

end Silmaril
