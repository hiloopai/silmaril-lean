module

public import Silmaril.SSA.Krishnaswami.Thread.FMap.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Prod.Thms
public import Silmaril.SSA.Krishnaswami.Thread.BigJoin.Thms
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Tok.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Tokens and parts (lab-assertions-threads.md §2)

* `LCell Fml`: a cell of a lock, `(q, s, R)`: a fraction `0 < q ≤ 1`, held or not, and a formula.  Two
  cells compose if they have the same formula, at most one is held, and the fractions add up to
  at most `1`.  They are cells in the sense of `Thread/FMap.lean`.
* `Tok 𝔸 Fml`: tokens.  A finite map from ids to formulas, the handles, which cannot be shared;
  and a finite map from locks to cells.
* `Part 𝔸 W Fml`: a part of the state of the model, and tokens.  With `open scoped SSA.ProdAlg` it is
  a nominal separation algebra, and `part_W1` is (W1) for it.
* `hdl a Q`, `cell ℓ c`: the parts with one token and an empty part of the state.
* `hdl_sub`, `cell_sub`, `cell_full_sub`: what the tokens of a whole part are, if it has such a part.
* `join_hdl_of_not_mem`, `join_hdl_erase`, `join_cell_of_not_mem`, `join_cell_erase`, `cell_flip`: a token
  is added to, taken from, or changed in a whole part.

`Fml` is any nominal set.  The tokens do not use the meaning of a formula.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-- A cell of a lock: a fraction, whether the lock is held by the owner of this cell, and the
formula of the lock. -/
@[ext] structure LCell (Fml : Type*) where
  /-- the fraction -/
  q : ℚ
  /-- the owner of the cell holds the lock -/
  held : Bool
  /-- the formula of the lock -/
  fml : Fml
  pos : 0 < q
  le : q ≤ 1

namespace LCell

variable {𝔸 : Type*} {Fml : Type*}

/-- The whole cell. -/
def full (s : Bool) (R : Fml) : LCell Fml := ⟨1, s, R, one_pos, le_refl 1⟩

/-- The cell, held or not. -/
def setHeld (c : LCell Fml) (s : Bool) : LCell Fml := ⟨c.q, s, c.fml, c.pos, c.le⟩

@[simp] theorem full_q (s : Bool) (R : Fml) : (full s R).q = 1 := rfl

@[simp] theorem full_held (s : Bool) (R : Fml) : (full s R).held = s := rfl

@[simp] theorem full_fml (s : Bool) (R : Fml) : (full s R).fml = R := rfl

@[simp] theorem setHeld_q (c : LCell Fml) (s : Bool) : (c.setHeld s).q = c.q := rfl

@[simp] theorem setHeld_held (c : LCell Fml) (s : Bool) : (c.setHeld s).held = s := rfl

@[simp] theorem setHeld_fml (c : LCell Fml) (s : Bool) : (c.setHeld s).fml = c.fml := rfl

@[simp] theorem setHeld_full (s s' : Bool) (R : Fml) : (full s R).setHeld s' = full s' R := rfl

end LCell

end SSA
