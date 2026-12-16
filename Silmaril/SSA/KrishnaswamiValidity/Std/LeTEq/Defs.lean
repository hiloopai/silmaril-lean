module

public import Silmaril.SSA.Krishnaswami9BA.Std.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Le.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LeTEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `exit (ιl ())`, from any precondition: the type of the exit is `⊤`. -/
theorem Graded.exitL_der (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitL P Fx.one) := by
  unfold ltyTop exitL
  exact Graded.CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

/-- `exit (ιr ())`, from any precondition. -/
theorem Graded.exitR_der (P : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck]) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoDet)
      (.reg .part (ltyTop (𝔸 := 𝔸)).wk exitR P Fx.one) := by
  unfold ltyTop exitR
  exact Graded.CDerOn.exit (fun _ h => h) .part _ (Fx.le_refl _) fun _ _ _ => trivial

end

end Std

end SSA
