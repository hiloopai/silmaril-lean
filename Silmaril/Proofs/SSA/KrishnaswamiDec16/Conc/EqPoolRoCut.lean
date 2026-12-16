module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCut.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem PoolEqAtD16.proof_discard {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Lc : LTyRD16 T.parts Γ (.arr A)} {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T Γ l .reg)
    (hro : CRoRegD16 c P) (htot : CValidRegTD16 Lc c P)
    (hv : CValidRegD16 L (.slet (.lam r.wk) c) P) (hv' : CValidRegD16 L r P) :
    PoolEqAtD16 (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTmD16.slet (.lam r.wk) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seqD16]
    congr 1
    funext a
    exact CTmD16.den_wk r γ a
  rw [e] at s1 ⊢
  have eq := Pool.EquivSRev.discard_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    ((CTmD16.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegTD16.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAtD16.proof_duplicate {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T (A :: A :: Γ) l .reg) (hro : CRoRegD16 c P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidRegD16 L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTmD16.slet (.lam (.slet (.lam r) c.wk)) c).den γ =
      Tree.bind (c.den γ) fun a => Tree.bind (c.den γ) fun b =>
        r.den (((γ, a), b) : I.env (A :: A :: Γ)) := by
    rw [den_seqD16]
    congr 1
    funext a
    rw [den_seqD16, CTmD16.den_wk]
  have e' : (CTmD16.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => r.den (((γ, a), a) : I.env (A :: A :: Γ)) := by
    rw [den_seqD16]
    congr 1
    funext a
    rw [CTmD16.den_subst₁, val_var_zD16]
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivSRev.duplicate_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
    ((CTmD16.supports_den c γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂D16 r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro γ q hq D hD hqD)
    s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAtD16.proof_commuteRo {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
    {c₁ : CTmD16 T Γ (.arr A) .reg} {c₂ : CTmD16 T Γ (.arr B) .reg} (r : CTmD16 T (B :: A :: Γ) l .reg)
    (hro₁ : CRoRegD16 c₁ P) (hro₂ : CRoRegD16 c₂ P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidRegD16 L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    PoolEqAtD16 (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTmD16.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) fun b =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seqD16]
    congr 1
    funext a
    rw [den_seqD16, CTmD16.den_wk]
  have e' : (CTmD16.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seqD16]
    congr 1
    funext b
    rw [den_seqD16, CTmD16.den_wk]
    congr 1
    funext a
    exact den_swapD16 r γ a b
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivSRev.commute_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
    ((CTmD16.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
    ((CTmD16.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂D16 r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro₁ γ q hq D hD hqD)
    (hro₂ γ q hq D hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

end Laws

end Ref

end SSA
