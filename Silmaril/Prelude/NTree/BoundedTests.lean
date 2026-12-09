module

import Silmaril.Prelude.NTree.BoundedThms

/-! # Tests for `NTokensOf`, `NBytesOf`, `NTokensBounded`

Kernel-checked properties of the dependent size-indexed storage types.
-/

namespace Silmaril.NTree.BoundedTests

open Silmaril

/-! ## NTokensOf -/

-- empty: index 0
example : (NTokensOf.empty (τ := Nat)).count_ok = rfl := rfl
example : (NTokensOf.empty (τ := Nat)).toList = [] := by decide +kernel
example : (NTokensOf.empty (τ := Nat)).get? 0 = none := by decide +kernel

-- singleton: index 1
example : (NTokensOf.singleton 42).toList = [42] := by decide +kernel
example : (NTokensOf.singleton 42).get? 0 = some 42 := by decide +kernel
example : (NTokensOf.singleton 42).get? 1 = none := by decide +kernel

-- mk from a concrete tree
example :
    let t : NTokens Nat := NTree.branch [NTree.leaf 1, NTree.leaf 2, NTree.leaf 3] [1,1,1] 3
    let x := NTokensOf.mk t (by decide +kernel) rfl
    x.toList = [1, 2, 3] ∧ x.get? 0 = some 1 ∧ x.get? 2 = some 3 ∧ x.get? 3 = none :=
  by decide +kernel

-- mk' from a tree with auto-computed index
example :
    let t : NTokens Nat := NTree.branch [NTree.leaf 10, NTree.leaf 20] [1, 1] 2
    let x := NTokensOf.mk' t (by decide +kernel)
    x.count_ok = rfl ∧ x.toList.length = 2 := by
  constructor <;> rfl

-- forget/construction roundtrip
example :
    let t : NTokens Nat := NTree.branch [NTree.leaf 7] [1] 1
    let x := NTokensOf.mk t (by decide +kernel) rfl
    x.forget = t := rfl

/-! ## NBytesOf -/

-- empty: index 0
example : (NBytesOf.empty).toList = [] := by decide +kernel
example : (NBytesOf.empty).get? 0 = none := by decide +kernel

-- packed: a 3-byte payload
-- 0xABCDEF in little-endian: byte0=0xEF=239, byte1=0xCD=205, byte2=0xAB=171
example : (NBytesOf.packed 3 0xABCDEF).get? 0 = some 0xEF := by decide +kernel
example : (NBytesOf.packed 3 0xABCDEF).get? 1 = some 0xCD := by decide +kernel
example : (NBytesOf.packed 3 0xABCDEF).get? 2 = some 0xAB := by decide +kernel
example : (NBytesOf.packed 3 0xABCDEF).get? 3 = none := by decide +kernel

-- packed toList agrees with leafBytes
example : (NBytesOf.packed 3 0xABCDEF).toList = NBytes.leafBytes (NBytes.rawPayload 3 0xABCDEF) := rfl

-- forget/construction roundtrip
example :
    let t : NBytes := NTree.leaf (NBytes.rawPayload 2 0xBEEF)
    let x := NBytesOf.mk t rfl rfl
    x.forget = t := rfl

-- toList_length theorem instance
example :
    let x := NBytesOf.packed 4 0x12345678
    x.toList.length = 4 :=
  NBytesOf.toList_length _

/-! ## NTokensBounded -/

-- ofExact preserves val
example :
    let x := NTokensOf.singleton (42 : Nat)
    (NTokensBounded.ofExact x).val = x.val := rfl

-- weaken increases bound: a singleton (count 1) fits within bound 5
example :
    let x : NTokensBounded Nat 1 := NTokensBounded.ofExact (NTokensOf.singleton 42)
    let y := NTokensBounded.weaken (m := 1) (n := 5) (by omega) x
    y.count ≤ 5 := by
  intro x y; exact y.count_le

-- toExact recovers exact tree
example :
    let x : NTokensBounded Nat 3 := ⟨NTokens.empty, rfl, Nat.zero_le _⟩
    x.toExact.val = NTokens.empty := rfl

-- toExact count
example :
    let x := NTokensBounded.ofExact (NTokensOf.singleton (99 : Nat))
    x.count = 1 := by decide +kernel

end Silmaril.NTree.BoundedTests
