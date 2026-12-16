module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Ex.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ex.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k : S.LTy} {L : LTyRD16 T.parts Γ l}
  {A : S.Ty}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

theorem CValidRegD16.proof_ex {r : CTmD16 T Γ l .reg} {P : CAssnD16 T (A :: Γ)}
    (h : CValidRegD16 L.wk r.wk P) : CValidRegD16 L r P.ex := fun γ q hq D hD hqD => by
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) q ha (D ∪ supp a)
    (by rw [supp_consD16]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left)
  unfold SafeAtD16 at h1 ⊢
  rw [CTmD16.den_wk, postD_wkD16] at h1
  exact Machine.SafeDRev.conseq
    (Machine.SafeDRev.forget_names (ModelD16.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono hD (supports_postDD16 L γ q.2)) (supports_emptyPartsD16 _)
      (supports_mono hD (r.supports_den γ)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

theorem CValidLabD16.proof_ex {t : CTmD16 T Γ l (.lab k)} {M : LTyRD16 T.parts (A :: Γ) k}
    (h : CValidLabD16 L.wk t.wk M) : CValidLabD16 L t M.ex := fun γ e q hq D hD hqD => by
  rw [LTyRD16.at_ex] at hq
  obtain ⟨a, ha⟩ := hq
  have h1 := h (γ, a) e q ha (D ∪ supp a)
    (by
      rw [supp_consD16]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left)
  unfold SafeAtD16 at h1 ⊢
  rw [CTmD16.den_wk, postD_wkD16] at h1
  exact Machine.SafeDRev.conseq
    (Machine.SafeDRev.forget_names (ModelD16.mt_equivariant hE) hW1 T.sem_smul
      (supports_mono (Finset.subset_union_left.trans hD) (supports_postDD16 L γ q.2))
      (supports_emptyPartsD16 _) (supports_mono hD ((t.funSupports_den γ).apply e)) hqD h1)
    (fun _ _ hy => hy.1) fun _ _ hy => hy.1

end Ref

end SSA
