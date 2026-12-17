module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}
variable {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_not_faultsNow_of_validRuns {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {Post : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {a : I.T X} {k : X → T.Tr Y} (hs : Pool.HasStart I.sig Y T.sem D p)
    (hv : Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D (Tree.bind (Tree.thrF a) k) p) :
    ¬ I.Mt.FaultsNow a p.1 := by
  rintro ⟨⟨kd, v⟩, κ, rfl, hn⟩
  rw [Tree.thrF_node_mk, Tree.bind_node] at hv
  exact hv.step_ne_none hs hn

theorem proof_equivRet_thrF_bind (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {a a' : I.T X} {k : X → T.Tr Y} (hp : supp p ⊆ D) (ha : Supports (↑D : Set 𝔸) a)
    (ha' : Supports (↑D : Set 𝔸) a') (hk : FunSupports (↑D : Set 𝔸) k)
    (hag : I.Mt.AgreeNom D a a' p.1)
    (v1 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.thrF a) k) p)
    (v2 : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.thrF a') k) p) :
    Pool.EquivRet I.Mt T.sem D (Tree.bind (Tree.thrF a) k) (Tree.bind (Tree.thrF a') k) p := by
  have hp1 : supp p.1 ⊆ D :=
    (show supp p.1 ⊆ supp p from supp_prod (𝔸 := 𝔸) p.1 p.2 ▸ Finset.subset_union_left).trans hp
  have hd : FunSupports (↑D : Set 𝔸)
      (fun x : X => (Tree.ret (.inl x) : Tree I.sig.R (Tree.End 𝔸 T.Fml I.sig X))) :=
    fun π _ x => Tree.smul_ret π _
  have hsa := Tree.supports_cut (Tree.thrF_supports (Fml := T.Fml) ha)
  have hsa' := Tree.supports_cut (Tree.thrF_supports (Fml := T.Fml) ha')
  rw [Tree.cut_thrF] at hsa hsa'
  have hcut : I.Mt.AgreeNom D (Tree.cut (Tree.bind (Tree.thrF a) k))
      (Tree.cut (Tree.bind (Tree.thrF a') k)) p.1 := by
    rw [Tree.cut_bind (Tree.thrF_supports ha), Tree.cut_bind (Tree.thrF_supports ha'),
      Tree.cut_thrF, Tree.cut_thrF]
    exact Machine.AgreeNom.bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 hsa hsa'
      hp1 (Tree.funSupports_cutThen hk) (Tree.funSupports_cutThen hk)
      (Machine.AgreeNom.bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1 ha ha' hp1
        hd hd hag fun x h' _ => Machine.AgreeNom.refl _ _ _)
      fun x h' _ => Machine.AgreeNom.refl _ _ _
  exact Pool.EquivR.of_cut hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
    (Model.mt_not_blocked hnb) v1 v2 hcut

theorem proof_AgreeAtRuns_poolEqAtRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : SSA.SC.AgreeAtRuns s s' P)
    (hv : (scRuns T).ValidReg L s P) (hv' : (scRuns T).ValidReg L s' P) :
    PoolEqAtRuns s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have v1 := SSA.Ref.validRuns_any (hv γ q hq D hD hqD)
  have v2 := SSA.Ref.validRuns_any (hv' γ q hq D hD hqD)
  by_cases hst : Pool.HasStart I.sig (I.lab l) T.sem D q.1
  · rw [e] at v1 ⊢
    rw [e'] at v2 ⊢
    exact proof_equivRet_thrF_bind hE hI hW1 hnb hqD ha ha' hk
      (hag (proof_not_faultsNow_of_validRuns hst v1) (proof_not_faultsNow_of_validRuns hst v2)) v1 v2
  · exact ⟨Pool.LeR.of_not_hasStart hst v1.sup v2.sup, Pool.LeR.of_not_hasStart hst v2.sup v1.sup⟩

end SSA.V4b3f8f5b.Ref
