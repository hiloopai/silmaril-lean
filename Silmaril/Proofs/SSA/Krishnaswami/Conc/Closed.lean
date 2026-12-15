module

public import Silmaril.SSA.Krishnaswami.Conc.Closed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

theorem _root_.SSA.Machine.Sub.proof_withSched {S₀ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₀.Arg k)]
    [∀ k, Nominal 𝔸 (S₀.Ret k)] {M' M : Machine 𝔸 S₀ W} (h : M'.Sub M) :
    M'.withSched.Sub M.withSched := fun a w => by
  obtain ⟨k, v⟩ := a
  rcases k with k | (_ | _ | _)
  · exact h ⟨k, v⟩ w
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem proof_supports_exitPost {A : S.Ty} (Q : CAssn T [A]) (o : Obs) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPost Q o) :=
  supports_set fun π _ _ ⟨O', hy⟩ => ⟨O', Q.smul_mem π _ _ hy⟩

theorem CValidReg.proof_run_triple [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg} (hr : CValidReg (.arr A Q φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.Triple
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) := by
  refine Machine.run_triple_safeT (tot := False) (sem := T.sem) (lvl := T.lvl)
    (Model.mt_equivariant hE) hW1 (proof_supports_exitPost Q _) fun h hh => ⟨supp h,
      subset_rfl, ?_⟩
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hr PUnit.unit _ (hPre h hh) (supp h) hγ hp
  exact (Machine.SafeD.safeT (fun f => f) T.lvl hs ⊤ ∅).conseq
    (fun _ _ y hy => ⟨hy, False.elim⟩) fun _ _ => subset_rfl

theorem proof_supports_exitPostT {A : S.Ty} (Q : CAssn T [A]) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (exitPostT Q) :=
  supports_set fun π _ _ hy => Q.smul_mem π _ _ hy

theorem CValidRegT.proof_run_tripleTotal [Nonempty T.Fml] (hE : I.mach.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) := by
  refine Machine.run_tripleTotal (tot := True) (sem := T.sem) (lvl := T.lvl) trivial
    (Model.mt_equivariant hE) hW1 (proof_supports_exitPostT Q) fun h hh => ⟨supp h,
      subset_rfl, ?_⟩
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hp : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := hr PUnit.unit _ (hPre h hh) (supp h) hγ hp ⊤ ∅ (Obs.allows_self _ _)
  unfold SafeAtT at hs
  refine (Machine.SafeDTot.conseq hs (fun O' _ y hy => ?_) fun _ _ => subset_rfl).safeTot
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
