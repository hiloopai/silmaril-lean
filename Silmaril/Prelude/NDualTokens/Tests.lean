module

import Silmaril.Prelude.NDualTokens.Thms

/-! # Tests for `NDualTokens`

Kernel-checked properties of the dual-indexed n-ary token tree.
Each `example` is verified by `decide +kernel` so the Lean kernel (not compiled code)
checks the claim.

## Coverage
- Well-formed constructors (empty, singleton, unary, binary, ternary, nested branches)
- `wf_branch` / `wf_ofFin` conditions
- `tokenCount` and `byteSpan` cached values
- `getByToken?` routing (flat, nested, miss)
- `getByByte?` routing (flat, zero-width, miss, interior)
- `toList` denotation
- `NDualTokens.empty`, `singleton`, `ofList`
- `listGetByByte?` denotational spec
- `toList_length` and `toList_byteSpan` theorem instances
-/

namespace Silmaril.NDualTokens.Tests

open Silmaril Silmaril.NDualTree Silmaril.NDualTokens

/-! ## Well-formed constructors -/

-- empty: zero tokens, zero byte span
example : (NDualTree.empty (τ := Nat)).wf = true := by decide +kernel
example : (NDualTree.empty (τ := Nat)).tokenCount = 0 := by decide +kernel
example : (NDualTree.empty (τ := Nat)).byteSpan = 0 := by decide +kernel

-- singleton (leaf): one token, its width
example : (NDualTree.singleton 'a' 1).wf = true := by decide +kernel
example : (NDualTree.singleton 'a' 1).tokenCount = 1 := by decide +kernel
example : (NDualTree.singleton 'a' 1).byteSpan = 1 := by decide +kernel

-- zero-width singleton
example : (NDualTree.singleton 'z' 0).wf = true := by decide +kernel
example : (NDualTree.singleton 'z' 0).tokenCount = 1 := by decide +kernel
example : (NDualTree.singleton 'z' 0).byteSpan = 0 := by decide +kernel

-- unary branch: single-element branch
example :
    let t : NDualTree Char := branch [leaf 'a' 2] [1] [2] 1 2
    t.wf = true := by decide +kernel

-- binary branch
example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    t.wf = true := by decide +kernel

-- ternary branch with zero-width middle
example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 0, leaf 'c' 3] [1, 1, 1] [1, 0, 3] 3 4
    t.wf = true := by decide +kernel

-- nested: branch of branches
example :
    let left  : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    let right : NDualTree Char := branch [leaf 'c' 0, leaf 'd' 3] [1, 1] [0, 3] 2 3
    let t : NDualTree Char := branch [left, right] [2, 2] [3, 3] 4 6
    t.wf = true := by decide +kernel

/-! ## tokenCount and byteSpan -/

-- flat binary
example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    t.tokenCount = 2 ∧ t.byteSpan = 3 := by decide +kernel

-- nested
example :
    let left  : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    let right : NDualTree Char := branch [leaf 'c' 0, leaf 'd' 3] [1, 1] [0, 3] 2 3
    let t : NDualTree Char := branch [left, right] [2, 2] [3, 3] 4 6
    t.tokenCount = 4 ∧ t.byteSpan = 6 := by decide +kernel

/-! ## toList denotation -/

example : (NDualTree.empty (τ := Char)).toList = [] := by decide +kernel
example : (NDualTree.singleton 'a' 3).toList = [('a', 3)] := by decide +kernel

example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2, leaf 'c' 0] [1, 1, 1] [1, 2, 0] 3 3
    t.toList = [('a', 1), ('b', 2), ('c', 0)] := by decide +kernel

example :
    let left  : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    let right : NDualTree Char := branch [leaf 'c' 0, leaf 'd' 3] [1, 1] [0, 3] 2 3
    let t : NDualTree Char := branch [left, right] [2, 2] [3, 3] 4 6
    t.toList = [('a', 1), ('b', 2), ('c', 0), ('d', 3)] := by decide +kernel

/-! ## getByToken? routing -/

-- empty: miss at any index
example : (NDualTree.empty (τ := Char)).getByToken? 0 = none := by decide +kernel

-- singleton: index 0 hit, index 1 miss
example : (NDualTree.singleton 'x' 2).getByToken? 0 = some ('x', 2) := by decide +kernel
example : (NDualTree.singleton 'x' 2).getByToken? 1 = none := by decide +kernel

-- flat 3-ary: routing picks correct child
example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2, leaf 'c' 0] [1, 1, 1] [1, 2, 0] 3 3
    t.getByToken? 0 = some ('a', 1) ∧
    t.getByToken? 1 = some ('b', 2) ∧
    t.getByToken? 2 = some ('c', 0) ∧
    t.getByToken? 3 = none := by decide +kernel

-- nested routing
example :
    let left  : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    let right : NDualTree Char := branch [leaf 'c' 0, leaf 'd' 3] [1, 1] [0, 3] 2 3
    let t : NDualTree Char := branch [left, right] [2, 2] [3, 3] 4 6
    t.getByToken? 0 = some ('a', 1) ∧
    t.getByToken? 1 = some ('b', 2) ∧
    t.getByToken? 2 = some ('c', 0) ∧
    t.getByToken? 3 = some ('d', 3) ∧
    t.getByToken? 4 = none := by decide +kernel

/-! ## getByByte? routing -/

-- empty: miss at any byte
example : (NDualTree.empty (τ := Char)).getByByte? 0 = none := by decide +kernel

-- singleton with width 2: bytes 0 and 1 hit, byte 2 miss
example : (NDualTree.singleton 'x' 2).getByByte? 0 = some ('x', 2) := by decide +kernel
example : (NDualTree.singleton 'x' 2).getByByte? 1 = some ('x', 2) := by decide +kernel
example : (NDualTree.singleton 'x' 2).getByByte? 2 = none := by decide +kernel

-- zero-width token: no byte hits
example : (NDualTree.singleton 'z' 0).getByByte? 0 = none := by decide +kernel

-- flat 4-ary with zero-width interior token
-- tokens: a→[0,1), b→[1,3), c→∅ (zero-width), d→[3,6)
example :
    let t : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2, leaf 'c' 0, leaf 'd' 3]
      [1, 1, 1, 1] [1, 2, 0, 3] 4 6
    t.getByByte? 0 = some ('a', 1) ∧
    t.getByByte? 1 = some ('b', 2) ∧
    t.getByByte? 2 = some ('b', 2) ∧
    -- offset 3: start of 'd' (zero-width 'c' is transparent)
    t.getByByte? 3 = some ('d', 3) ∧
    t.getByByte? 4 = some ('d', 3) ∧
    t.getByByte? 5 = some ('d', 3) ∧
    t.getByByte? 6 = none := by decide +kernel

-- unary branch: routing through single child
example :
    let inner : NDualTree Char := branch [leaf 'x' 4] [1] [4] 1 4
    let t : NDualTree Char := branch [inner] [1] [4] 1 4
    t.getByByte? 0 = some ('x', 4) ∧
    t.getByByte? 3 = some ('x', 4) ∧
    t.getByByte? 4 = none := by decide +kernel

-- nested: interior byte routing between children
example :
    let left  : NDualTree Char := branch [leaf 'a' 1, leaf 'b' 2] [1, 1] [1, 2] 2 3
    let right : NDualTree Char := branch [leaf 'c' 0, leaf 'd' 3] [1, 1] [0, 3] 2 3
    let t : NDualTree Char := branch [left, right] [2, 2] [3, 3] 4 6
    t.getByByte? 0 = some ('a', 1) ∧
    t.getByByte? 1 = some ('b', 2) ∧
    t.getByByte? 2 = some ('b', 2) ∧
    -- byte 3 is in 'd' (c has zero-width, transparent)
    t.getByByte? 3 = some ('d', 3) ∧
    t.getByByte? 5 = some ('d', 3) ∧
    t.getByByte? 6 = none := by decide +kernel

/-! ## listGetByByte? denotational spec -/

-- listGetByByte? agrees with getByByte? on the denotation
example :
    let items : List (Char × Nat) := [('a', 1), ('b', 2), ('c', 0), ('d', 3)]
    NDualTokens.listGetByByte? items 0 = some ('a', 1) ∧
    NDualTokens.listGetByByte? items 1 = some ('b', 2) ∧
    NDualTokens.listGetByByte? items 2 = some ('b', 2) ∧
    NDualTokens.listGetByByte? items 3 = some ('d', 3) ∧
    NDualTokens.listGetByByte? items 6 = none := by decide +kernel

/-! ## NDualTokens.empty and singleton -/

example : (NDualTokens.empty (τ := Char)).size = 0 := by decide +kernel
example : (NDualTokens.empty (τ := Char)).byteSpan = 0 := by decide +kernel
example : (NDualTokens.empty (τ := Char)).getByToken? 0 = none := by decide +kernel
example : (NDualTokens.empty (τ := Char)).getByByte? 0 = none := by decide +kernel

example : (NDualTokens.singleton 'a' 3).size = 1 := by decide +kernel
example : (NDualTokens.singleton 'a' 3).byteSpan = 3 := by decide +kernel
example : (NDualTokens.singleton 'a' 3).getByToken? 0 = some ('a', 3) := by decide +kernel
example : (NDualTokens.singleton 'a' 3).getByByte? 1 = some ('a', 3) := by decide +kernel
example : (NDualTokens.singleton 'a' 3).getByByte? 3 = none := by decide +kernel

/-! ## ofFin constructor -/

example :
    let children : Fin 3 → NDualTree Char :=
      fun | ⟨0, _⟩ => leaf 'a' 1 | ⟨1, _⟩ => leaf 'b' 0 | ⟨_, _⟩ => leaf 'c' 2
    let t := NDualTree.ofFin 3 children
    t.wf = true ∧ t.tokenCount = 3 ∧ t.byteSpan = 3 ∧
    t.getByToken? 0 = some ('a', 1) ∧
    t.getByToken? 1 = some ('b', 0) ∧
    t.getByToken? 2 = some ('c', 2) ∧
    t.getByByte? 0 = some ('a', 1) ∧
    -- 'b' is zero-width: transparent
    t.getByByte? 1 = some ('c', 2) ∧
    t.getByByte? 2 = some ('c', 2) ∧
    t.getByByte? 3 = none := by decide +kernel

/-! ## toList_length and toList_byteSpan theorem instance checks -/

-- Verify the theorems hold on a concrete instance
example :
    let t : NDualTree Char :=
      branch [leaf 'a' 1, leaf 'b' 2, leaf 'c' 0] [1, 1, 1] [1, 2, 0] 3 3
    (t.toList.length = t.tokenCount) :=
  NDualTree.toList_length (by decide +kernel)

example :
    let t : NDualTree Char :=
      branch [leaf 'a' 1, leaf 'b' 2, leaf 'c' 0] [1, 1, 1] [1, 2, 0] 3 3
    ((t.toList.map Prod.snd).sum = t.byteSpan) :=
  NDualTree.toList_byteSpan (by decide +kernel)

end Silmaril.NDualTokens.Tests
