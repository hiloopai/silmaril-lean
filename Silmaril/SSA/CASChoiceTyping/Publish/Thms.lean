module

public import Silmaril.SSA.CASChoiceTyping.Publish.Defs
import Silmaril.Proofs.SSA.CASChoiceTyping.Publish

public section
namespace SSA.CASChoiceTyping
open CASChoice Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The context of `CASChoice.publish_ne` is itself resource typed with
the common hole judgment. The ordinary cell is owned at the final exit. -/
theorem publish_der (Ax : CAx (tested A).threads) (F : CAssn (tested A).threads []) :
    RunOrder.Ref.CCtxDer (specs (tested A)) (effects (tested A)) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.arr (.sum .unit .unit) F.wk Fx.none) F
      (.reg (.arr (.sum .unit .unit) (kept F).wk Fx.one) (publish A) F) :=
  Proofs.publish_der Ax F

end SSA.CASChoiceTyping
