module

import Silmaril.Prelude.NTokens.Thms

/-! Tests for `Silmaril.NTokens`.  All checked by the kernel via `decide +kernel`. -/

open Silmaril Silmaril.NTokens Silmaril.NTree

/-! ## Well-formed constructors -/

-- empty: zero tokens
example : (empty (τ := Nat)).wf = true := by decide +kernel

-- singleton (leaf): one token
example : (singleton 0).wf = true := by decide +kernel

-- unary branch: one child
example :
    let t : NTokens Nat := branch [leaf 42] [1] 1
    t.wf = true := by decide +kernel

-- binary branch: two children
example :
    let t : NTokens Nat := branch [leaf 1, leaf 2] [1, 1] 2
    t.wf = true := by decide +kernel

-- ternary branch: three children
example :
    let t : NTokens Nat := branch [leaf 10, leaf 20, leaf 30] [1, 1, 1] 3
    t.wf = true := by decide +kernel

-- nested: two branches as children
example :
    let left  : NTokens Nat := branch [leaf 1, leaf 2] [1, 1] 2
    let right : NTokens Nat := branch [leaf 3, leaf 4, leaf 5] [1, 1, 1] 3
    let t : NTokens Nat := branch [left, right] [2, 3] 5
    t.wf = true := by decide +kernel

/-! ## Zero-width tokens (token count still works; byte width is external) -/

-- Width zero is supplied externally; NTokens itself is agnostic.
example : byteOffset 0 7 = 0 := by decide +kernel
example : byteOffset 4 3 = 12 := by decide +kernel
example : tokenAtByte 4 12 = (3, 0) := by decide +kernel
example : tokenAtByte 4 13 = (3, 1) := by decide +kernel

/-! ## toList (denotation) -/

example : (empty (τ := Nat)).toList = [] := by decide +kernel

example : (singleton 42).toList = [42] := by decide +kernel

example :
    NTokens.toList (branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3 : NTokens Nat) = [1, 2, 3] :=
  by decide +kernel

-- nested: check that toList flattens in order
example :
    let left  : NTokens Nat := branch [leaf 1, leaf 2] [1, 1] 2
    let right : NTokens Nat := branch [leaf 3, leaf 4] [1, 1] 2
    let t : NTokens Nat := branch [left, right] [2, 2] 4
    t.toList = [1, 2, 3, 4] := by decide +kernel

/-! ## tokenCount -/

example : (empty (τ := Nat)).tokenCount = 0 := by decide +kernel
example : (singleton 99).tokenCount = 1 := by decide +kernel

example :
    NTokens.tokenCount (branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3 : NTokens Nat) = 3 :=
  by decide +kernel

/-! ## get? routing -/

-- Empty tree: out of range
example : (empty (τ := Nat)).get? 0 = none := by decide +kernel

-- Singleton (leaf): index 0 returns the token
example : (singleton 42).get? 0 = some 42 := by decide +kernel

-- Singleton (leaf): out of range
example : (singleton 42).get? 1 = none := by decide +kernel

-- Flat binary: routing picks left vs right child
example :
    let t : NTokens Nat := branch [leaf 10, leaf 20] [1, 1] 2
    t.get? 0 = some 10 ∧ t.get? 1 = some 20 ∧ t.get? 2 = none :=
  by decide +kernel

-- Nested routing: routes through inner branch caches
example :
    let left  : NTokens Nat := branch [leaf 1, leaf 2] [1, 1] 2
    let right : NTokens Nat := branch [leaf 3, leaf 4, leaf 5] [1, 1, 1] 3
    let t : NTokens Nat := branch [left, right] [2, 3] 5
    t.get? 0 = some 1 ∧ t.get? 1 = some 2 ∧
    t.get? 2 = some 3 ∧ t.get? 3 = some 4 ∧ t.get? 4 = some 5 ∧
    t.get? 5 = none :=
  by decide +kernel

/-! ## ofFin constructor -/

-- Build a 3-ary branch via Fin-indexed API, check wf and get?
example :
    let children : Fin 3 → NTokens Char :=
      fun | ⟨0, _⟩ => leaf 'a' | ⟨1, _⟩ => leaf 'b' | ⟨_, _⟩ => leaf 'c'
    let t := ofFin 3 children
    t.wf = true ∧ t.get? 0 = some 'a' ∧ t.get? 1 = some 'b' ∧
    t.get? 2 = some 'c' ∧ t.get? 3 = none :=
  by decide +kernel

/-! ## toList_length theorem instance check -/

-- Verify the theorem holds on a concrete instance
example :
    let t : NTokens Nat := branch [leaf 1, leaf 2, leaf 3] [1, 1, 1] 3
    t.toList.length = t.tokenCount :=
  NTokens.toList_length (by decide +kernel)
