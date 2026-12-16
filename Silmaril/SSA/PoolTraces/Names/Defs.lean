module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms

/-! An infinite trace over the countable atom set in Neel Krishnaswami's
concurrent model. The two programs are instances of his newlock–destroy law. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Names

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable (W : Type) [NomSepAlg ℕ W]

local instance partAlg : SepAlg (Part ℕ W PUnit) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ W PUnit)).toSepAlg

/-- The sole lock assertion requires exactly the empty part. -/
def emptyPred : PUnit → Set (Part ℕ W PUnit) := fun _ => {emp}

/-- In `live n a`, the environment owns lock `a`. The counter `n` is
a position in the word, not an atom. -/
inductive Position
  | start
  | between (n : ℕ)
  | live (n a : ℕ)

/-- Rename the lock but preserve the position in the sequence. -/
def relabel (π : FinPerm ℕ) : Position → Position
  | .start => .start
  | .between n => .between n
  | .live n a => .live n (π a)

instance : MulAction (FinPerm ℕ) Position where
  smul := relabel
  one_smul q := by cases q <;> rfl
  mul_smul _ _ q := by cases q <;> rfl

/-- Take the result of thread 0, then make and destroy a succession of
fresh locks. With fixed spellings they are exactly 1, 2, 3, … . -/
inductive Link (fixed : Bool) :
    Position → Finset ℕ → Finset ℕ → MvLbl ℕ W PUnit PUnit → Bool → Position → Prop
  | take : Link fixed .start ∅ ∅ (.cont 0 .unit emp none) false (.between 0)
  | make (n a) : (fixed = true → a = n + 1) →
      Link fixed (.between n) {a} {a} (.node (.newlock a .unit emp)) true (.live (n + 1) a)
  | free (n a) : Link fixed (.live n a) ∅ ∅ (.node (.destroy a emp)) false (.between n)

/-- Only the creation of a lock counts as a mark. -/
def supply (fixed : Bool) : Env ℕ W PUnit PUnit where
  Q := Position
  part
    | .live _ a => cell W a (LCell.full false .unit)
    | _ => emp
  move := Link W fixed

instance (fixed : Bool) : MulAction (FinPerm ℕ) (supply W fixed).Q :=
  inferInstanceAs (MulAction (FinPerm ℕ) Position)

variable (S : ActSig.{0})

/-- Return without any allocation. -/
noncomputable def plain : Tree (thrSigF ℕ PUnit S).R PUnit := Tree.ret .unit

/-- Use one fresh atom internally and then return. -/
noncomputable def reserve : Tree (thrSigF ℕ PUnit S).R PUnit :=
  newlockN .unit fun a => destroyN a (plain S)

end SSA.Pool.PoolTraces.Names
