module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit 7` -/
def exit7D16 {Γ : Ctx sigD16} : CTmD16 (thrD16 𝔸) Γ (.arr (Ty.base SBase.val)) .reg :=
  .app .stoup (numTD16 7)

/-- Over `x` and `v`: `free(x); exit v`. -/
def freeExitVD16 :
    CTmD16 (thrD16 𝔸) [Ty.base SBase.val, Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var (.s .z)) (.app .stoup (.var (.s .z)))

/-- Over `x`: `let v = read(x); free(x); exit v`. -/
def readFreeD16 : CTmD16 (thrD16 𝔸) [Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var .z) freeExitVD16

/-- Over `x`: `free(x); exit 7`. -/
def freeExitD16 : CTmD16 (thrD16 𝔸) [Ty.base SBase.loc] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var .z) (exit7D16 (Γ := [])).wk.wk

/-- The program: `let x = alloc(7); let v = read(x); free(x); exit v`. -/
def prog3D16 : CTmD16 (thrD16 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) readFreeD16

/-- The program after the read: `let x = alloc(7); free(x); exit 7`. -/
def prog3'D16 : CTmD16 (thrD16 𝔸) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) freeExitD16

/-- `free(x); exit v` at `v := 7` is `free(x); exit 7`. -/
theorem freeExitV_substD16 : (freeExitVD16 (𝔸 := 𝔸)).subst₁ (numTD16 7) = freeExitD16 := by
  simp only [freeExitVD16, freeExitD16, CTmD16.subst₁, CTmD16.subst, Tm.subst, exit7D16, Subst.cons, Subst.id,
    Subst.lift, Tm.up, Tm.wk, Tm.ren, numTD16, CTmD16.wk, CTmD16.ren]

/-- The postcondition, over the result `v`: `v = 7 ∧ emp`. -/
def post7D16 : CAssnD16 (thrD16 𝔸) [Ty.base SBase.val] := liftAD16 (thrD16 𝔸) (isNumD16 (.var .z) 7)

/-- The type of the exit: at `v` it has `obs(⊤, ∅) ∗ (v = 7 ∧ emp)`. -/
def lty7D16 : LTyRD16 (thrD16 𝔸).parts [] (.arr (Ty.base SBase.val)) :=
  LTyRD16.arr (I := (thrD16 𝔸).parts) (Ty.base SBase.val)
    ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post7D16) Fx.one

/-- The precondition after the `alloc`: `x ↦ 7 ∗ obs(⊤, ∅)`. -/
def mid7D16 : CAssnD16 (thrD16 𝔸) [Ty.base SBase.loc] :=
  (liftAD16 (thrD16 𝔸) (ptD16 (.var .z) (numTD16 7))).star (Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.loc] ⊤ ∅)

end

end Std

end SSA
