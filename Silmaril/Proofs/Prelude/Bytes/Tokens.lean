module

public import Silmaril.Prelude.Bytes.Tokens.Defs
import Silmaril.Proofs.Prelude.Bytes.Digits
import Silmaril.Proofs.Prelude.Bytes.Basic
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Tokens.Thms
import Init.Data.List.Basic
import Init.Omega

/-! Proofs for `Silmaril.Prelude.Bytes.Tokens.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Bytes.Tokens

open Silmaril Silmaril.KBytes

/-! ## UInt8 view helpers (flat-leaf form) -/

/-- The flat-leaf tree built from a `UInt8` token sequence has `toList = toks.toList`. -/
theorem ofUInt8Tokens_toList (toks : KTokens UInt8) :
    (ofUInt8Tokens toks).toList = toks.toList :=
  unpack_leVal toks.toList

/-- The flat-leaf tree built from a `UInt8` token sequence is well-formed. -/
theorem ofUInt8Tokens_wf (toks : KTokens UInt8) : (ofUInt8Tokens toks).wf = true := rfl

/-! ## Packed-leaf view helpers -/

/-- The right-chained tree from a packed-leaf list has `toList = flatMap unpack`. -/
theorem go_packed_toList : ∀ pls : List PackedLeaf,
    (ofPackedTokens.go pls).toList = pls.flatMap (fun pl => unpack pl.len pl.val)
  | [] => rfl
  | [pl] => by
      show (KBytes.leaf pl.len pl.val).toList = [pl].flatMap (fun p => unpack p.len p.val)
      simp [KBytes.toList]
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

/-! ## Right-inverse: tokens → KBytes → tokens -/

/-- Structural right-inverse at the list level: packed tokens → KBytes → tokens = id,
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

/-! ## Shape-preserving inverse on right-chains -/

/-- Every `KBytes` produces a nonempty packed-leaf token list. -/
theorem toPackedTokens_toList_ne_nil : ∀ kb : KBytes, kb.toPackedTokens.toList ≠ []
  | leaf n v => by simp [toPackedTokens, KTokens.toList_ofList]
  | node _ l r => by
      simp only [toPackedTokens, KTokens.toList_append]
      intro h
      apply toPackedTokens_toList_ne_nil l
      exact (List.append_eq_nil_iff.mp h).1

/-- The right-chained tree produced by `ofPackedTokens.go` is always right-chained. -/
theorem isRightChain_go : ∀ pls : List PackedLeaf, IsRightChain (ofPackedTokens.go pls)
  | [] => trivial
  | [_] => trivial
  | pl :: pl2 :: rest => ⟨⟨pl.len, pl.val, rfl⟩, isRightChain_go (pl2 :: rest)⟩

/-- For a well-formed right-chained `KBytes`, `ofPackedTokens (toPackedTokens kb) = kb`.
This is the shape-preserving structural inverse. -/
theorem go_toPackedTokens_eq : ∀ kb : KBytes, kb.wf = true → IsRightChain kb →
    ofPackedTokens.go kb.toPackedTokens.toList = kb
  | leaf n v, _, _ => by
      simp only [toPackedTokens, KTokens.toList_ofList]
      rfl
  | node m l r, hwf, hrc => by
      obtain ⟨⟨n, v, hl⟩, hrc_r⟩ := hrc
      subst hl
      have hwf_r : r.wf = true := (Silmaril.Proofs.Prelude.Bytes.wf_node.mp hwf).2.2
      have hlen : m = n + r.len := (Silmaril.Proofs.Prelude.Bytes.wf_node.mp hwf).1
      have ih := go_toPackedTokens_eq r hwf_r hrc_r
      have hne : r.toPackedTokens.toList ≠ [] := toPackedTokens_toList_ne_nil r
      obtain ⟨pl2, more, hmore⟩ : ∃ pl2 more, r.toPackedTokens.toList = pl2 :: more := by
        cases h : r.toPackedTokens.toList with
        | nil => exact absurd h hne
        | cons pl2 more => exact ⟨pl2, more, h⟩
      rw [hmore] at ih
      simp only [toPackedTokens, KTokens.toList_append, KTokens.toList_ofList]
      rw [hmore]
      show KBytes.node (n + (ofPackedTokens.go (pl2 :: more)).len) (KBytes.leaf n v)
              (ofPackedTokens.go (pl2 :: more)) = KBytes.node m (KBytes.leaf n v) r
      rw [ih, hlen]

end Silmaril.Proofs.Prelude.Bytes.Tokens
