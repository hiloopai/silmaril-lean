module

public import Silmaril.SSA.Krishnaswami.Thread.Parts.Thms

/-!
# A pool that observes an intermediate state

New example for Neel Krishnaswami's *ssa-v2*, concurrent model §§5.8–5.10.
The names are integers with their usual permutation action. The resource is
a natural number with the discrete action. See `docs/ssa/guides/ssa-pool-bisim-counter.md`.
-/

@[expose] public section

namespace Silmaril.SSA.PoolBisimCounter

open _root_.SSA Nom SepAlg
open scoped ProdAlg

/-- Every frame fits, and resources contain no names. -/
scoped instance resources : NomSepAlg ℤ ℕ where
  toNominal := Nominal.discrete ℤ ℕ
  Join h g w := h + g = w
  emp := 0
  join_comm h := (Nat.add_comm _ _).trans h
  join_assoc {a b c _ _} h h' :=
    ⟨b + c, rfl, (Nat.add_assoc a b c).symm.trans ((congrArg (· + c) h).trans h')⟩
  join_emp h := Nat.add_zero h
  join_func h h' := h.symm.trans h'
  join_cancel h h' := Nat.add_right_cancel (h.trans h'.symm)
  join_smul _ {_ _ _} h := h

/-- All three actions take and return unit. -/
inductive Op where
  | grow
  | halt
  | check

abbrev sig : ActSig := ⟨Op, fun _ => Unit, fun _ => Unit⟩

/-- Two interpretations of the final parent action. Neither permits a step. -/
inductive Halt where
  | block
  | fault

/-- A successful action makes no names. -/
def result (w : ℕ) : Res ℤ (Unit × ℕ) := Res.mk ∅ ((), w)

/-- The check is a no-op on positive whole states and faults at zero. -/
def machine (mode : Halt) : Machine ℤ sig ℕ where
  step a w :=
    match a.kind with
    | .grow => some {result (w + 1)}
    | .halt => match mode with
      | .block => some ∅
      | .fault => none
    | .check => if w = 0 then none else some {result w}

abbrev Share := Part ℤ ℕ Unit

/-- Use the original product algebra with the atom type fixed to `ℤ`. -/
scoped instance shareAlg : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

abbrev Thread := Tree (thrSigF ℤ Unit sig).R Unit

/-- Both fork annotations denote exactly the empty part, including empty tokens. -/
def sem (_ : Unit) : Set Share := {emp}

/-- Perform a base action and ignore the unit result. -/
noncomputable def perform (k : Op) (next : Thread) : Thread :=
  SSA.Tree.node ⟨.inl k, ()⟩ fun _ => next

/-- Neither parent can reach the return below `halt`. -/
noncomputable def waiting : Thread := perform .halt (Tree.ret ())

/-- The left parent increments its part once before halting. -/
noncomputable def growing : Thread := perform .grow waiting

/-- The only reachable bottom must come from a successful check. -/
noncomputable def child : Thread := perform .check ⊥

/-- The parent ignores the new identifier. The child is identical on both sides. -/
noncomputable def spawn (parent : Thread) : Thread :=
  SSA.Tree.node ⟨.inr .fork, ((), ())⟩ (Sum.elim (fun _ => parent) (fun _ => child))

end Silmaril.SSA.PoolBisimCounter
