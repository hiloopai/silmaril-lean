module

public import Silmaril.SSA.LoopConversion.Backup.Rule
public import Silmaril.SSA.LoopConversion.Alternatives.Thms

/-! Composing a backup with a change of parameter in Neel Krishnaswami's run semantics. -/

public section
namespace SSA.LoopConversion.Projected.Proofs
open Nom Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {m n p z : S.LTy}
  {J : LTyR T.parts Γ m} {U : LTyR T.parts Γ n} {V : LTyR T.parts Γ p} {Z : LTyR T.parts Γ z}
  {b : CTm T Γ ξ n (.lab m)} {f : CTm T Γ ξ p (.lab n)} {h : CTm T Γ ξ p (.lab m)}
  {r : CTm T Γ ξ m (.lab z)} {π : CTm T Γ ξ n (.lab z)}

theorem names (pure : π.Pure) (vp : CValidLab U π Z)
    (np : π.KeepsNames Z) (nf : f.KeepsNames U) : (CTm.slet f π).KeepsNames Z := by
  intro γ x y q hq ret
  obtain ⟨τ, map, _⟩ := pure.exists_map γ
  change Tree.bind (π.den γ x) (f.den γ) = Tree.ret y at ret
  rw [map, Tree.ret_bind] at ret
  have v := vp γ x q hq (supp γ ∪ supp x ∪ supp q.1)
    Finset.subset_union_left Finset.subset_union_right
  unfold SafeAt at v
  rw [map] at v
  obtain ⟨O, hO⟩ := v.unfold.ret _ rfl
  have mid := nf γ (τ x) y (q.1, q.2.set O) hO ret
  exact (np γ x (τ x) q hq (map x)).trans (Finset.union_subset
    (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) mid) Finset.subset_union_right)

theorem project {E : EqSem T} (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (vr : CValidLab J r Z) (vf : CValidLab V f U) (post : CEqLab E V h (.slet f b) J)
    (proj : CEqLab E U (r.ssubst b) π Z) : CEqLab E V (r.ssubst h) (.slet f π) Z := by
  intro γ x q hq D hd hp
  have a := post.slet (CEqLab.refl he hw vr) γ x q hq D hd hp
  have c := (CEqLab.refl he hw vf).slet proj γ x q hq D hd hp
  change RelAt E V γ D (Tree.bind ((r.ssubst b).den γ x) (f.den γ)) _ q at c
  rw [CTm.den_ssubst_lab, Tree.bind_assoc] at c
  rw [CTm.den_ssubst_lab]
  exact a.trans c

variable {he : I.mach.Equivariant} {hi : I.mach.NoInvent}
  {hw : NomSepAlg.W1 A W} {hl : ∀ a, I.mach.LocalAct a}

-- Preserve the original save and restore. To replay the same outcome it
-- suffices to postcompose the old one-way comparison with f.
theorem backup (aux : Labels.ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J U b)
    (pure : f.Pure) (vf : CValidLab V f U)
    (post : CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) V h (.slet f b) J) :
    Labels.ForwardBackup (PoolOrders.SC.EqSem.pool T he hi hw hl) J V h := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  obtain ⟨z, Z, a, r, π, va, vr, vp, pp, undo, rep, cmp⟩ := aux
  have fe := CEqLab.refl (E := E) he hw vf
  have pe := fe.slet (CEqLab.refl he hw vp)
  refine ⟨z, Z, a, r, .slet f π, va, vr, pe.left, .slet pure pp, undo, ?_, ?_⟩
  · intro γ x q hq D hd hp
    have eq := ((fe.slet rep).trans post.symm) γ x q hq D hd hp
    change RelAt E V γ D (Tree.bind ((a.ssubst π).den γ x) (f.den γ)) _ q at eq
    rw [CTm.den_ssubst_lab, Tree.bind_assoc] at eq
    rw [CTm.den_ssubst_lab]
    exact eq
  intro γ x q hq D hd hp
  have pr := (post.slet (CEqLab.refl he hw vr)) γ x q hq D hd hp
  have one := cmp γ x q hq D hd hp
  rw [CTm.den_ssubst_lab] at one ⊢
  change RelAt E V γ D _ (Tree.bind (r.den γ x) fun y => Tree.bind (b.den γ y) (f.den γ)) q at pr
  rw [← Tree.bind_assoc] at pr
  exact (Pool.LeRet.bind_left hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (f.funSupports_den γ) (Finset.subset_union_left.trans hd)
    one (pe γ x q hq D hd hp).2.2.1.valid pr.2.2.2.valid).trans pr.2.2.2

end SSA.LoopConversion.Projected.Proofs
