module

import Silmaril.Prelude.NBytes.Equiv.Thms
import Silmaril.Prelude.NTokens.Equiv.Thms

/-! # Combined examples: byte denotation vs. token denotation for packed payloads

`NBytes` stores named `NBytes.Payload` leaves and `NTokens τ` stores `τ` leaves.
Their relations are distinct and their payload types are independent:

| Relation | `a ≡ b` iff |
|----------|-------------|
| `NBytes.Equiv a b` | `a.toList = b.toList` where `toList` expands each `NBytes.Payload` into its little-endian bytes |
| `NTokens.Equiv a b` | `a.toList = b.toList` where `toList` returns each token unchanged |

The two setoids and quotients are exposed only as named definitions.

## Payloads

`NBytes.rawPayload len val` stores `len` little-endian bytes with the explicit legacy low-width wrap.
An `NTokens (Nat × Nat)` leaf stores the pair `(len, val)` as one token. These examples keep the two payload APIs separate.
-/

open Silmaril Silmaril.NBytes Silmaril.NTokens Silmaril.NTree

-- ---------------------------------------------------------------------------
-- 1. The same tree is Not NBytes-equivalent to a different-payload tree,
--    but IS NTokens-equivalent (tokens are compared structurally, not by bytes)
-- ---------------------------------------------------------------------------

/-- Two `(2, v)` leaves with different values are NOT byte-equivalent: different bytes. -/
example : ¬ NBytes.Equiv (NTree.leaf (NBytes.rawPayload 2 0xBEEF)) (NTree.leaf (NBytes.rawPayload 2 0x1234)) := by
  decide +kernel

/-- But as token trees, different packed values are NOT token-equivalent either
    (the token IS the pair `(2, 0xBEEF)` vs. `(2, 0x1234)`). -/
example : ¬ NTokens.Equiv (NTree.leaf (2, 0xBEEF)) (NTree.leaf (2, 0x1234)) := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- 2. The key difference: a split layout is byte-equivalent but NOT token-equivalent
-- ---------------------------------------------------------------------------

/-- `(2, 0xBEEF)` and `(1, 0xEF) :: (1, 0xBE)` yield the same bytes → byte-equivalent. -/
example :
    NBytes.Equiv
      (NTree.leaf (NBytes.rawPayload 2 0xBEEF))
      (NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2) := by
  decide +kernel

/-- But as token trees, the TOKENS differ: one token `(2, 0xBEEF)` vs.
    two tokens `(1, 0xEF)` and `(1, 0xBE)` → NOT token-equivalent. -/
example :
    ¬ NTokens.Equiv
        (NTree.leaf (2, 0xBEEF))
        (NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2) := by
  decide +kernel

-- ---------------------------------------------------------------------------
-- 3. The two setoids produce distinct quotient elements for the same tree pair
-- ---------------------------------------------------------------------------

/-- The two trees are in the same `NBytes.Q` equivalence class. -/
example :
    NBytes.Q.mk (NTree.leaf (NBytes.rawPayload 2 0xBEEF)) =
    NBytes.Q.mk (NTree.branch [NTree.leaf (NBytes.rawPayload 1 0xEF), NTree.leaf (NBytes.rawPayload 1 0xBE)] [1, 1] 2) :=
  NBytes.Q.sound (by decide +kernel)

/-- But they are in DIFFERENT `NTokens.Q (Nat × Nat)` equivalence classes. -/
example :
    NTokens.Q.mk (NTree.leaf (2, 0xBEEF)) ≠
    NTokens.Q.mk (NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2) := by
  intro h
  have heq : NTokens.Equiv (NTree.leaf (2, 0xBEEF))
      (NTree.branch [NTree.leaf (1, 0xEF), NTree.leaf (1, 0xBE)] [1, 1] 2) :=
    Quotient.exact h
  exact absurd heq (by decide +kernel)

-- ---------------------------------------------------------------------------
-- 4. Q.lift: use the quotient to define denotation functions
-- ---------------------------------------------------------------------------

/-- `Q.lift` lets you define a function on equivalence classes.
    The byte-length function respects `NBytes.Equiv`. -/
def byteListQ : NBytes.Q → List Nat :=
  NBytes.Q.lift NBytes.toList (fun _ _ h => h)

example : byteListQ (NBytes.Q.mk (NTree.leaf (NBytes.rawPayload 2 0xBEEF))) = [0xEF, 0xBE] := by
  decide +kernel

/-- For token trees, the token-list function respects `NTokens.Equiv`. -/
def tokenListQ : NTokens.Q (Nat × Nat) → List (Nat × Nat) :=
  NTokens.Q.lift NTokens.toList (fun _ _ h => h)

example :
    tokenListQ (NTokens.Q.mk (NTree.leaf (2, 0xBEEF))) = [(2, 0xBEEF)] := by
  decide +kernel
