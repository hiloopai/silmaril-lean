module

public import Silmaril.Prelude.Bytes.Tokens.Defs
import Silmaril.Proofs.Prelude.Bytes.Digits
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Bytes.Tokens.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Bytes.Tokens

open Silmaril Silmaril.KBytes

/-! ## UInt8 view helpers -/

/-- `UInt8.ofNat` is a left inverse of `UInt8.toNat`. -/
theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b :=
  UInt8.toNat.inj (by simp only [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt b.toNat_lt)

/-- The right-chained tree built from a byte list has that list as `toList`. -/
theorem go_uint8_toList : ∀ bs : List UInt8, (ofUInt8Tokens.go bs).toList = bs
  | [] => rfl
  | [b] => by
      show (KBytes.leaf 1 b.toNat).toList = [b]
      simp only [KBytes.toList, unpack, List.append_nil]
      exact congrArg (· :: []) (uint8_ofNat_toNat b)
  | b :: b2 :: rest => by
      have ih := go_uint8_toList (b2 :: rest)
      show (KBytes.node (1 + (ofUInt8Tokens.go (b2 :: rest)).len)
              (KBytes.leaf 1 b.toNat) (ofUInt8Tokens.go (b2 :: rest))).toList = b :: b2 :: rest
      simp only [KBytes.toList, unpack, List.append_nil, ih]
      exact congrArg (· :: b2 :: rest) (uint8_ofNat_toNat b)

/-- The right-chained tree built from a byte list is well-formed. -/
theorem go_uint8_wf : ∀ bs : List UInt8, (ofUInt8Tokens.go bs).wf = true
  | [] => rfl
  | [b] => rfl
  | b :: b2 :: rest => by
      show (KBytes.node (1 + (ofUInt8Tokens.go (b2 :: rest)).len)
              (KBytes.leaf 1 b.toNat) (ofUInt8Tokens.go (b2 :: rest))).wf = true
      simp only [KBytes.wf, KBytes.len, beq_self_eq_true, Bool.true_and]
      exact go_uint8_wf (b2 :: rest)

/-! ## Packed-leaf view helpers -/

/-- The right-chained tree from a packed-leaf list has toList = flatMap of unpack. -/
theorem go_packed_toList : ∀ pls : List PackedLeaf,
    (ofPackedTokens.go pls).toList = pls.flatMap (fun pl => unpack pl.len pl.val)
  | [] => rfl
  | [pl] => by
      show (KBytes.leaf pl.len pl.val).toList = [pl].flatMap (fun p => unpack p.len p.val)
      simp [KBytes.toList, List.flatMap_cons, List.flatMap_nil]
  | pl :: pl2 :: rest => by
      have ih := go_packed_toList (pl2 :: rest)
      show (KBytes.node (pl.len + (ofPackedTokens.go (pl2 :: rest)).len)
              (KBytes.leaf pl.len pl.val) (ofPackedTokens.go (pl2 :: rest))).toList =
            (pl :: pl2 :: rest).flatMap (fun p => unpack p.len p.val)
      simp only [KBytes.toList, List.flatMap_cons, ih]

/-- The right-chained tree from a packed-leaf list is well-formed. -/
theorem go_packed_wf : ∀ pls : List PackedLeaf, (ofPackedTokens.go pls).wf = true
  | [] => rfl
  | [pl] => rfl
  | pl :: pl2 :: rest => by
      show (KBytes.node (pl.len + (ofPackedTokens.go (pl2 :: rest)).len)
              (KBytes.leaf pl.len pl.val) (ofPackedTokens.go (pl2 :: rest))).wf = true
      simp only [KBytes.wf, KBytes.len, beq_self_eq_true, Bool.true_and]
      exact go_packed_wf (pl2 :: rest)

/-- The packed-leaf tokens' byte denotation commutes with `KBytes.toList`. -/
theorem toPackedTokens_flatMap : ∀ kb : KBytes,
    kb.toPackedTokens.toList.flatMap (fun pl => unpack pl.len pl.val) = kb.toList
  | leaf n v => by
      simp [toPackedTokens, KTokens.toList_ofList, List.flatMap_cons, List.flatMap_nil,
            KBytes.toList]
  | node _ l r => by
      simp only [toPackedTokens, KTokens.toList_append, List.flatMap_append,
                 toPackedTokens_flatMap l, toPackedTokens_flatMap r, KBytes.toList]

/-- Structural inverse at the list level: packed tokens → KBytes → packed tokens = id,
for nonempty lists. -/
theorem toPackedTokens_go_toList : ∀ pls : List PackedLeaf, 0 < pls.length →
    (ofPackedTokens.go pls).toPackedTokens.toList = pls
  | [], h => absurd h (by decide)
  | [pl], _ => by
      show (KBytes.leaf pl.len pl.val).toPackedTokens.toList = [pl]
      simp only [toPackedTokens, KTokens.toList_ofList]
      exact congrArg (· :: []) (by cases pl; rfl)
  | pl :: pl2 :: rest, _ => by
      have ih := toPackedTokens_go_toList (pl2 :: rest) (by simp)
      show (KBytes.node (pl.len + (ofPackedTokens.go (pl2 :: rest)).len)
              (KBytes.leaf pl.len pl.val) (ofPackedTokens.go (pl2 :: rest))).toPackedTokens.toList =
            pl :: pl2 :: rest
      simp only [toPackedTokens, KTokens.toList_append, KTokens.toList_ofList, ih]
      exact congrArg (· :: pl2 :: rest) (by cases pl; rfl)

end Silmaril.Proofs.Prelude.Bytes.Tokens
