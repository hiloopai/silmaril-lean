module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms

/-!
# A lock with a name as payload

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ObserverWorld.Payload

open Nom SepAlg Pool
open _root_.SSA.Designated.Ref.RunLimit
open SplitJoin (Owned)
open LockBudget (names data share holding predicate)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

/-- Immediate feedback. The projection erases the input atom. -/
def body {X : Type} (x : X) : (thr ℕ).Tr (Unit ⊕ X) := Tree.ret (.inr x)

def erase (_ : ℕ) : Unit := ()

def table (i : ℕ) := (heldTbl (W := Heap ℕ) 0 predicate).lkIns 0 (predicate, .free (data (.name i)))

/-- The loop input and the contents of the free lock can vary independently. -/
def pool (x i : ℕ) : LockBudget.Config := Cfg.one (table i) 2 (Tree.dagger body x) (share false) none

/-- A waiting observer owns only the other half of the lock.
After acquiring it, the observer owns its payload too. -/
def part : ℕ ⊕ ℕ → Owned
  | .inl _ => share false
  | .inr i => holding (.name i)

inductive Event : ℕ ⊕ ℕ → LockBudget.Label → Bool → ℕ ⊕ ℕ → Prop
  | take (i : ℕ) : Event (.inl i) (.node (.acquire 0 (data (.name i)))) false (.inr i)
  | mark (i : ℕ) : Event (.inr i) .quiet true (.inr i)

abbrev observer : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit where
  Q := ℕ ⊕ ℕ
  part := part
  move q B N l b r := B = ∅ ∧ N = ∅ ∧ Event q l b r

abbrev system := sys (model ℕ).Mt (thr ℕ).sem observer

end
end SSA.Designated.SC.Std.ObserverWorld.Payload
