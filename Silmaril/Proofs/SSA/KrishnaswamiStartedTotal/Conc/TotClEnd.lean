module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClEnd.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_scTotCl_run_tripleTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hv : (scTotCl T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) := by
  refine V5f8fd950.SC.Pool.TotCl.run_tripleTotal (sem := T.sem) (lvl := T.lvl) hW1 (Model.mt_persAct hL hW1)
    (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul (Model.mt_not_blocked hnb)
    (supports_exitPostT Q) fun h hh => ?_
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hv PUnit.unit _ (hPre h hh) (supp h) hγ hp ⊤ ∅ (Obs.allows_self _ _)
  refine ⟨supp h, subset_rfl, V5f8fd950.SC.Pool.TotCl.conseq hs (fun O' _ y hy => ?_) fun _ _ => subset_rfl⟩
  obtain ⟨⟨qo, qq, ⟨ho1, ho2⟩, hqq, hj⟩, -⟩ := hy
  have h2 : Join qo.2 qq.2 (Obs.obs ⊤ O') := hj.2
  rw [ho2] at h2
  have hqq2 : qq.2 = Obs.none := by
    rcases Obs.join_iff.1 h2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Obs.noConfusion h
    · exact h
  have hO' : O' = ∅ := by
    rw [hqq2] at h2
    have e2 := join_func h2 (Obs.join_none_right _)
    simp only [Obs.obs.injEq] at e2
    exact e2.2
  have h1 : Join qo.1 qq.1 y.2 := hj.1
  rw [ho1] at h1
  have e1 : y.2 = qq.1 := join_func h1 (join_comm (join_emp qq.1))
  refine ⟨?_, fun _ => hO'⟩
  show ((y.2, Obs.none) : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])
  rw [e1, ← hqq2]
  exact hqq

end SSA.V5f8fd950.Ref
