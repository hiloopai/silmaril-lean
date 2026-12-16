module

public import Silmaril.SSA.ThreadLaws.Commute.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-!
# Local divergence beside an environment

New standard heap example for **Neel Krishnaswami**, *SSA v2*,
`notes/concurrent/equations.md` §4.13 at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open scoped ProdAlg

noncomputable section

/-- Krishnaswami's standard heap and thread model with integer names. -/
abbrev T := thr ℤ

local instance : SepAlg (Part ℤ (Heap ℤ) T.Fml) :=
  (inferInstance : NomSepAlg ℤ (Part ℤ (Heap ℤ) T.Fml)).toSepAlg

/-- One variable for the address to free. -/
abbrev Γ : Ctx sig := [Ty.base SBase.loc]

/-- The full points-to resource for the address in the context. -/
def owns : FmlIn T Γ := (BodyIn.ptAny (.var .z)).fml 0

/-- The precise empty formula. -/
def empty : FmlIn T Γ := BodyIn.emp.fml 0

/-- All three programs have a unit exit and leave the empty part on return. -/
abbrev L : LTyR T.parts Γ (.arr .unit) := .arr .unit empty.wk.assn Fx.one

/-- Unguarded recursion always takes the back edge. -/
def spin : CTm T Γ (.arr .unit) .reg := .app (.fix .stoup (.snd .stoup)) .unit

/-- Give up the only heap cell with the standard free instruction. -/
def free : CTm T Γ (.arr .unit) .reg := .op SEOp.free (.var .z) (.app .stoup .unit)

/-- Ignore the unit result and return. -/
abbrev done : CTm T (.unit :: Γ) (.arr .unit) .reg := CTm.retUnit T _

/-- Location 1 is the argument. Thread 0 starts with that cell. -/
abbrev arg : (model ℤ).env Γ := ((), (1 : ℤ))

/-- Cell 1 holds the numeral zero. There are no tokens. -/
def full : Part ℤ (Heap ℤ) T.Fml := statePart (Heap.single 1 (.num 0))

/-- One quiet move from the empty part to the cell. It requires the pool to fit
before and after, so it succeeds only when the thread has given up the cell. -/
abbrev observer : Pool.Env ℤ (Heap ℤ) T.Fml Unit where
  Q := Part ℤ (Heap ℤ) T.Fml
  part := id
  move q B N l mark q' := q = emp ∧ B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ mark = true ∧ q' = full

/-- Initial names cover the program variable, the cell and the id of the thread. -/
def known : Finset ℤ := insert 0 (supp (𝔸 := ℤ) arg ∪ supp (𝔸 := ℤ) full)

/-- The four terms with a unit result and the empty postcondition for the child. -/
def forms (P : FmlIn T Γ) (c d : CTm T Γ (.arr .unit) .reg) : List (CTm T Γ (.arr .unit) .reg) :=
  [Commute.left c d done, Commute.early P empty c d done,
   Commute.late P empty c d done, Commute.right c d done]

/-- Krishnaswami's closed scheduler observation at the one-cell heap. -/
abbrev closedOut (r : CTm T Γ (.arr .unit) .reg) :=
  (model ℤ).Mt.withSched.out (run (St.init (Tree.forget (r.den arg)))) full.1

end

end Silmaril.SSA.ThreadLaws.Nontermination
