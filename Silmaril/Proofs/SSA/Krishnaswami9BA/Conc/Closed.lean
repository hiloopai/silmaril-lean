module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

theorem CValidReg9BA.proof_run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTm9BA T [] .nil (.arr A) .reg} (hr : CValidReg9BA (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) := by
  refine Machine.run_triple_safeT (tot := False) (sem := T.sem) (lvl := T.lvl)
    (ModelD16.mt_equivariant hE) hW1 (supports_exitPostD16 Q _) fun h hh => ⟨supp h,
      subset_rfl, ?_⟩
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hr PUnit.unit _ (hPre h hh) (supp h) hγ hp
  exact (Machine.SafeDRev.safeT (fun f => f) T.lvl hs ⊤ ∅).conseq
    (fun _ _ y hy => ⟨hy, False.elim⟩) fun _ _ => subset_rfl

theorem CValidRegT9BA.proof_run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
    {r : CTm9BA T [] .nil (.arr A) .reg}
    (hr : CValidRegT9BA (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostTD16 Q)) := by
  refine Machine.run_tripleTotal (tot := True) (sem := T.sem) (lvl := T.lvl) trivial
    (ModelD16.mt_equivariant hE) hW1 (supports_exitPostTD16 Q) fun h hh => ⟨supp h,
      subset_rfl, ?_⟩
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hr PUnit.unit _ (hPre h hh) (supp h) hγ hp ⊤ ∅ (Obs.allows_self _ _)
  unfold SafeAtTD16 at hs
  refine (Machine.SafeDTotRev.conseq hs (fun O' _ y hy => ?_) fun _ _ => subset_rfl).safeTot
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

end Ref

end SSA
