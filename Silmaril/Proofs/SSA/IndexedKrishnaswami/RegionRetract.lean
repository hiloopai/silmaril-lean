module

public import Silmaril.SSA.IndexedKrishnaswami.Lex
public import Silmaril.SSA.IndexedKrishnaswami.Ord
public import Silmaril.SSA.IndexedKrishnaswami.Retract

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed
open SSA.EEC (VTy Stoup)

variable {S : Sig}

theorem expand_quote_region (d : Dialect) {Γ L : Ctx S} :
    (t : Rgn S Γ L) → (Region.quote d t).expand = t
  | .br x v => congrArg (Rgn.br x) (Expr.expand_quote d v)
  | .let_ v t => by
      change Rgn.let_ (Expr.quote d v).expand (Region.quote d t).expand = _
      rw [Expr.expand_quote d v, expand_quote_region d t]
  | .letpair v t => by
      change Rgn.letpair (Expr.quote d v).expand (Region.quote d t).expand = _
      rw [Expr.expand_quote d v, expand_quote_region d t]
  | .case v t u => by
      change Rgn.case (Expr.quote d v).expand (Region.quote d t).expand (Region.quote d u).expand = _
      rw [Expr.expand_quote d v, expand_quote_region d t, expand_quote_region d u]
  | .wh N t W => by
      simp only [Region.expand, Region.quote, expand_quote_region d t]
      congr 1
      funext A i
      exact expand_quote_region d (W i)

theorem expand_quote_atom (d : Dialect) {Γ : Ctx S} {A : S.Ty} :
    (t : SSA.Ord.Val S Γ A) → (Atom.quote d t).expand = t
  | .var x => rfl
  | .unit => rfl
  | .pair v w => by
      change SSA.Ord.Val.pair (Atom.quote d v).expand (Atom.quote d w).expand = _
      rw [expand_quote_atom d v, expand_quote_atom d w]
  | .inl v => congrArg (SSA.Ord.Val.inl) (expand_quote_atom d v)
  | .inr v => congrArg (SSA.Ord.Val.inr) (expand_quote_atom d v)

theorem expand_quote_exit (d : Dialect) {Γ J : Ctx S} :
    (t : SSA.Ord.Tmr S Γ J) → (Exit.quote d t).expand = t
  | .br x v => congrArg (SSA.Ord.Tmr.br x) (expand_quote_atom d v)
  | .case v t u => by
      change SSA.Ord.Tmr.case (Atom.quote d v).expand (Exit.quote d t).expand (Exit.quote d u).expand = _
      rw [expand_quote_atom d v, expand_quote_exit d t, expand_quote_exit d u]
  | .abort v => congrArg (SSA.Ord.Tmr.abort) (expand_quote_atom d v)

theorem expand_quote_block (d : Dialect) {Γ Δ J : Ctx S} :
    (t : SSA.Ord.Blk S Γ Δ J) → (Block.quote d t).expand = t
  | .end_ b => congrArg (SSA.Ord.Blk.end_) (expand_quote_exit d b)
  | .let_ v t => by
      change SSA.Ord.Blk.let_ (Atom.quote d v).expand (Block.quote d t).expand = _
      rw [expand_quote_atom d v, expand_quote_block d t]
  | .pop p v t => by
      change SSA.Ord.Blk.pop p (Atom.quote d v).expand (Block.quote d t).expand = _
      rw [expand_quote_atom d v, expand_quote_block d t]
  | .eop f v t => by
      change SSA.Ord.Blk.eop f (Atom.quote d v).expand (Block.quote d t).expand = _
      rw [expand_quote_atom d v, expand_quote_block d t]
  | .letpair v t => by
      change SSA.Ord.Blk.letpair (Atom.quote d v).expand (Block.quote d t).expand = _
      rw [expand_quote_atom d v, expand_quote_block d t]

end Silmaril.Proofs.SSA.IndexedKrishnaswami
