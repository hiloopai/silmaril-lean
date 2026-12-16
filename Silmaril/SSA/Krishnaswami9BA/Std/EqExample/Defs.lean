module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqExample.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit 7` -/
def exit79BA {Γ : Ctx sigD16} : CTm9BA (thrD16 𝔸) Γ (Comp.all9BA Γ) (.arr (Ty.base SBase.val)) .reg :=
  .app .stoup (numTD16 7)

/-- Over `x` and `v`: `free(x); exit v`. -/
def freeExitV9BA :
    CTm9BA (thrD16 𝔸) [Ty.base SBase.val, Ty.base SBase.loc] (Comp.all9BA _)
        (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var (.s .z)) (.app .stoup (.var (.s .z)))

/-- Over `x`: `let v = read(x); free(x); exit v`. -/
def readFree9BA : CTm9BA (thrD16 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.read (.var .z) freeExitV9BA

/-- Over `x`: `free(x); exit 7`. -/
def freeExit9BA : CTm9BA (thrD16 𝔸) [Ty.base SBase.loc] (Comp.all9BA _) (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.free (.var .z) (exit79BA (Γ := [])).wk.wk

/-- The program: `let x = alloc(7); let v = read(x); free(x); exit v`. -/
def prog39BA : CTm9BA (thrD16 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) readFree9BA

/-- The program after the read: `let x = alloc(7); free(x); exit 7`. -/
def prog3'9BA : CTm9BA (thrD16 𝔸) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 7) freeExit9BA

/-- `free(x); exit v` at `v := 7` is `free(x); exit 7`. -/
theorem freeExitV_subst9BA : (freeExitV9BA (𝔸 := 𝔸)).subst₁ (numTD16 7) = freeExit9BA := by
  simp only [freeExitV9BA, freeExit9BA, CTm9BA.subst₁, CTm9BA.subst, Tm.subst, exit79BA, MSubst.liftC_val,
    MSubst.one, MSubst.consC_val, MSubst.id, Subst.cons, Subst.id,
    Subst.lift, Tm.up, Tm.wk, Tm.ren, numTD16, CTm9BA.wk, CTm9BA.ren]

end

end Std

end SSA
