module

public import Silmaril.SSA.Krishnaswami.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ex.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
  {A : S.Ty}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CValidRegRev.proof_ex {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)}
    (h : CValidRegRev L.wk r.wk P) : CValidRegRev L r P.ex := fun γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) q ha (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold SafeAtRev at h1 ⊢
  rw [CTm.den_wk, postD_wk] at h1
  exact Machine.SafeDRev.conseq
    (Machine.SafeDRev.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono hD (supports_postD L γ q.2)) (supports_emptyParts _)
      (supports_mono hD (r.supports_den γ)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem CValidLabRev.proof_ex {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLabRev L.wk t.wk M) : CValidLabRev L t M.ex := fun γ e q hq D hD hqD => by
  rw [LTyR.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) e q ha (D ∪ supp a)
    (by
      rw [supp_cons]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  unfold SafeAtRev at h1 ⊢
  rw [CTm.den_wk, postD_wk] at h1
  exact Machine.SafeDRev.conseq
    (Machine.SafeDRev.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono (Finset.subset_union_left.trans hD) (supports_postD L γ q.2))
      (supports_emptyParts _) (supports_mono hD ((t.funSupports_den γ).apply e)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

end Ref

end SSA
