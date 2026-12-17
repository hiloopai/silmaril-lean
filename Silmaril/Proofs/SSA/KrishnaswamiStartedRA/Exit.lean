module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.PoolAdequacy.Thms

/-!
# Closed regions returning the full observation

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.Ref.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open V5f8fd950.Ref (scTotCl scTotCl_run_tripleTotal)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)
  {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

omit [NomSepAlg 𝔸 Mem] in
/-- At each admitted heap, run validity gives the exit assertion with no observation. -/
theorem scTotCl_validRuns_exit
    (hv : (scTotCl T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    SSA.Pool.ValidRuns I.Mt T.sem (fun _ => exitPostT Q) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hv PUnit.unit _ hh (supp h) hγ hp ⊤ ∅ (Obs.allows_self _ _)
  refine (V5f8fd950.SC.Pool.TotCl.validRuns (V5f8fd950.SC.Pool.TotCl.conseq (Q' := fun _ _ => exitPostT Q)
    (Sp' := fun _ _ => ∅) hs (fun O' _ y hy => ?_) fun _ _ => subset_rfl)).conseq
    (fun _ _ ⟨_, hy⟩ => hy) fun _ _ ⟨_, hr⟩ => hr
  obtain ⟨⟨qo, qq, ⟨ho1, ho2⟩, hqq, hj⟩, -⟩ := hy
  have h2 : Join qo.2 qq.2 (Obs.obs ⊤ O') := hj.2
  rw [ho2] at h2
  have hqq2 : qq.2 = Obs.none := by
    rcases Obs.join_iff.1 h2 with ⟨h, -⟩ | ⟨h, -⟩
    · exact Obs.noConfusion h
    · exact h
  have h1 : Join qo.1 qq.1 y.2 := hj.1
  rw [ho1] at h1
  have e1 : y.2 = qq.1 := join_func h1 (join_comm (join_emp qq.1))
  show ((y.2, Obs.none) : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])
  rw [e1, ← hqq2]
  exact hqq

end SSA.V933cfb5a.Ref.Proofs
