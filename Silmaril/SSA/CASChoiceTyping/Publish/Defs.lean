module

public import Silmaril.SSA.CASChoiceTyping.Defs
public import Silmaril.SSA.CASChoice.Context.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.CtxTy.Thms

@[expose] public section
namespace SSA.CASChoiceTyping
open CASChoice Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The input assertion and ownership of one additional ordinary zero cell. -/
noncomputable def kept (F : CAssn (tested A).threads []) : CAssn (tested A).threads [] :=
  let q : FmlIn (tested A).threads [.base .loc] :=
    ⟨fun γ => .pts γ.2 (.num 0), fun _ _ => rfl, 0, fun _ => rfl⟩
  (q.assn.star F.wk).ex

end SSA.CASChoiceTyping
