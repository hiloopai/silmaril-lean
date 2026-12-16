module

public import Silmaril.SSA.IndexedKrishnaswami.FlatSubst
public import Silmaril.SSA.IndexedKrishnaswami.Unpack
import Silmaril.Proofs.SSA.IndexedKrishnaswami.FlatSubst
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Unpack

/-! # Commutation with the source interpretation of flat SSA blocks -/

public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ Ξ Δ J : Ctx S} {A : S.Ty}

theorem AtomSubst.lift_toSubst (σ : AtomSubst d Γ Ξ) :
    (σ.lift (A := A)).toSubst = σ.toSubst.lift :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.lift_subst σ

theorem Atom.subst_tm (σ : AtomSubst d Γ Ξ) (v : Atom d S Γ A) :
    (v.subst σ).expand.tm = v.expand.tm.subst σ.toSubst :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.atom_subst σ v

theorem Exit.subst_rgn (σ : AtomSubst d Γ Ξ) (t : Exit d S Γ J) :
    (t.subst σ).expand.rgn = t.expand.rgn.subst σ.toSubst :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.exit_subst σ t

theorem Block.subst_rgn (σ : AtomSubst d Γ Ξ) (b : Block d S Γ Δ J) :
    (b.subst σ).expand.rgn = b.expand.rgn.subst σ.toSubst :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.block_subst σ b

theorem Block.unpack_rgn {n : Nat} (X : Fin n → S.Ty) (v : Atom d S Γ (product.fold X))
    (b : Block d S (SSA.Ord.ext Γ (bindings X)) Δ J) :
    (unpack X v b).expand.rgn =
      (Region.unpack X (Expr.quote d v.expand.tm) (Region.quote d b.expand.rgn)).expand :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.unpack_rgn X v b

end SSA.Indexed
