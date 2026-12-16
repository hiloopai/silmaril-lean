module

public import Silmaril.SSA.IndexedKrishnaswami.Unpack

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {S : Sig} {d : Dialect}

theorem unpack_rgn {Γ Δ J : Ctx S} :
    ∀ {n : Nat} (A : Fin n → S.Ty) (v : Atom d S Γ (Indexed.product.fold A))
      (b : Block d S (SSA.Ord.ext Γ (bindings A)) Δ J),
      (Block.unpack A v b).expand.rgn =
        (Region.unpack A (Expr.quote d v.expand.tm) (Region.quote d b.expand.rgn)).expand
  | 0, _, v, b => congrArg₂ Rgn.let_ (Expr.expand_quote d v.expand.tm).symm
      (Region.expand_quote d b.expand.rgn).symm
  | 1, _, v, b => congrArg₂ Rgn.let_ (Expr.expand_quote d v.expand.tm).symm
      (Region.expand_quote d b.expand.rgn).symm
  | 2, _, v, b => congrArg₂ Rgn.letpair (Expr.expand_quote d v.expand.tm).symm
      (Region.expand_quote d b.expand.rgn).symm
  | _ + 3, A, v, b => congrArg₂ Rgn.letpair (Expr.expand_quote d v.expand.tm).symm
      (unpack_rgn (fun i => A i.succ) (.var .z) b)

end Silmaril.Proofs.SSA.IndexedKrishnaswami
