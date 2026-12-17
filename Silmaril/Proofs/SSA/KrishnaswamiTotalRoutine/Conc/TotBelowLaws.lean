module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawsRuns.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Thread.PoolTotBelowLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotBelowLaws.lean
   Revision 1d6c8bd434038c55485d537832a945dc6a7d673c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l k : S.LTy}

theorem TotalRoutineProofs.scTotBelow_ret : (scTotBelow T).Ret := fun {_ Post D e q} he hK hq => by
  have hv : ValidP Post D (Tree.ret e) q := scRuns_ret (T := T) he hK hq
  exact ⟨hv, D, Tree.ret e, subset_rfl,
    _root_.SSA.Pool.LeR.refl (hv.conseq (fun _ _ _ => trivial) fun _ => subset_rfl),
    scTot_ret (T := T) he hK hq⟩

theorem TotalRoutineProofs.scTotBelow_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTotBelow T).Frame :=
  fun {_ Post _ F D _ q} h hq hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    obtain ⟨hv, D₁, w, hD, hle, ht⟩ := h q₁ hq₁ ((supp_left_of_join hW1 hj).trans hqD)
    exact ⟨ValidP.frame hW1 hv hf hj, D₁, w, hD,
      SSA.Pool.Frame8126df13.LeRet.frame_runs hW1 T.sem_smul hle hj.1,
      fun m O ha => SafePT.frame (ht m O (ha.left hj.2)) hf hj ha⟩

theorem TotalRoutineProofs.scTotBelow_run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hv : (scTotBelow T).ValidReg (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) := by
  refine SC.Pool.TotBelow.run_tripleTotal (sem := T.sem) (lvl := T.lvl) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) hW1 (Model.mt_not_blocked hnb) (supports_exitPostT Q)
    fun h hh => ?_
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  obtain ⟨-, D₁, w, hD, hle, ht⟩ := hv PUnit.unit _ (hPre h hh) (supp h) hγ hp
  refine ⟨supp h, subset_rfl, D₁, w, hD, hle, ?_⟩
  have hs := ht ⊤ ∅ (Obs.allows_self _ _)
  unfold SSA.Designated.SC.SafePT at hs
  refine Machine.SafeDTotRev.conseq hs (fun O' _ y hy => ?_) fun _ _ => subset_rfl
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

end SSA.Designated.Ref
