module

public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The standard model: an equation between two programs, derived

The program

    let x = alloc(7);
    let v = read(x);
    free(x);
    exit v

is equal to `exit 7`, from `obs(⊤, ∅)`, at the exit that has `v = 7 ∧ emp`.

* `Std.prog3`, `Std.exit7`: the two programs, closed terms of `CTm`.
* `Std.prog3_eq`: the equation, derived with the heap equations `ax 𝔸` and without `eq-effect`
  (`CDerOn` at `CRule.NoEqEffect`): under the `alloc`, by its congruence, `read` gives
  `free(x); exit 7`; then `alloc-free`.  No law of threads is used.

What (T2) says of it is `Std.prog3_pool_proved` (`Std/EqPoolRoCut.lean`): both programs are valid,
and their pools show the same.

Each use of a law asks a typing derivation of each side: four derivations, of at most three
steps.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit 7` -/
def exit7 {Γ : Ctx sig} : CTm (thr 𝔸) Γ (.arr (Ty.base SBase.val)) .reg :=
  .app .stoup (numT 7)

/-- Over `x` and `v`: `free(x); exit v`. -/
def freeExitV :
    CTm (thr 𝔸) [Ty.base SBase.val, Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.free (.var (.s .z)) (.app .stoup (.var (.s .z)))

/-- Over `x`: `let v = read(x); free(x); exit v`. -/
def readFree : CTm (thr 𝔸) [Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.read (.var .z) freeExitV

/-- Over `x`: `free(x); exit 7`. -/
def freeExit : CTm (thr 𝔸) [Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.free (.var .z) (exit7 (Γ := [])).wk.wk

/-- The program: `let x = alloc(7); let v = read(x); free(x); exit v`. -/
def prog3 : CTm (thr 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 7) readFree

/-- The program after the read: `let x = alloc(7); free(x); exit 7`. -/
def prog3' : CTm (thr 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT 7) freeExit

/-- `free(x); exit v` at `v := 7` is `free(x); exit 7`. -/
theorem freeExitV_subst : (freeExitV (𝔸 := 𝔸)).subst₁ (numT 7) = freeExit := by
  simp only [freeExitV, freeExit, CTm.subst₁, CTm.subst, Tm.subst, exit7, Subst.cons, Subst.id,
    Subst.lift, Tm.up, Tm.wk, Tm.ren, numT, CTm.wk, CTm.ren]

/-- The postcondition, over the result `v`: `v = 7 ∧ emp`. -/
def post7 : CAssn (thr 𝔸) [Ty.base SBase.val] := liftA (thr 𝔸) (isNum (.var .z) 7)

/-- The type of the exit: at `v` it has `obs(⊤, ∅) ∗ (v = 7 ∧ emp)`. -/
def lty7 : LTyR (thr 𝔸).parts [] (.arr (Ty.base SBase.val)) :=
  LTyR.arr (I := (thr 𝔸).parts) (Ty.base SBase.val)
    ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post7) Fx.one

/-- The precondition after the `alloc`: `x ↦ 7 ∗ obs(⊤, ∅)`. -/
def mid7 : CAssn (thr 𝔸) [Ty.base SBase.loc] :=
  (liftA (thr 𝔸) (pt (.var .z) (numT 7))).star (Ref.obsA (thr 𝔸) [Ty.base SBase.loc] ⊤ ∅)

end

end Std

end SSA
