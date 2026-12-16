module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit 7` -/
def exit7 {Γ : Ctx sigD16} : CTm (thr 𝔸) Γ (Comp.all9BA Γ) (.arr (Ty.base SBase.val)) .reg :=
  .app .stoup (numTD16 7)

/-- Over `x` and `v`: `free(x); exit v`. -/
def freeExitV :
    CTm (thr 𝔸) [Ty.base SBase.val, Ty.base SBase.loc] (Comp.all9BA _)
        (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var (.s .z)) (.app .stoup (.var (.s .z)))

/-- Over `x`: `let v = read(x); free(x); exit v`. -/
def readFree : CTm (thr 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var .z) freeExitV

/-- Over `x`: `free(x); exit 7`. -/
def freeExit : CTm (thr 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var .z) (exit7 (Γ := [])).wk.wk

/-- The program: `let x = alloc(7); let v = read(x); free(x); exit v`. -/
def prog3 : CTm (thr 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) readFree

/-- The program after the read: `let x = alloc(7); free(x); exit 7`. -/
def prog3' : CTm (thr 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) freeExit

/-- `free(x); exit v` at `v := 7` is `free(x); exit 7`. -/
theorem freeExitV_subst : (freeExitV (𝔸 := 𝔸)).subst₁ (numTD16 7) = freeExit := by
  simp only [freeExitV, freeExit, Ref.CTm.subst₁, Ref.CTm.subst, Tm.subst, exit7, MSubst.liftC_val, MSubst.one, MSubst.consC_val, MSubst.id, Subst.cons,
      Subst.id,
    Subst.lift, Tm.up, Tm.wk, Tm.ren, numTD16, Ref.CTm.wk, Ref.CTm.ren]

/-- The postcondition, over the result `v`: `v = 7 ∧ emp`. -/
def post7 : CAssn (thr 𝔸) [Ty.base SBase.val] := liftA (thr 𝔸) (isNum (.var .z) 7)

/-- The type of the exit: at `v` it has `obs(⊤, ∅) ∗ (v = 7 ∧ emp)`. -/
def lty7 : LTyR (thr 𝔸).parts [] (.arr (Ty.base SBase.val)) :=
  LTyR.arr (I := (thr 𝔸).parts) (Ty.base SBase.val)
    ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post7) Fx.one

/-- The precondition after the `alloc`: `x ↦ 7 ∗ obs(⊤, ∅)`. -/
def mid7 : CAssn (thr 𝔸) [Ty.base SBase.loc] :=
  (liftA (thr 𝔸) (pt (.var .z) (numTD16 7))).star (Ref.obsA (thr 𝔸) [Ty.base SBase.loc] ⊤ ∅)

end

end SC.Std

end SSA.Designated
