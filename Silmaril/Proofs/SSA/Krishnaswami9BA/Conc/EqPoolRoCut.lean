module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCut.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem PoolEqAt9BA.proof_discard {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {Lc : LTyRD16 T.parts Γ (.arr A)} {c : CTm9BA T Γ ξ (.arr A) .reg} (r : CTm9BA T Γ ξ l .reg)
    (hro : CRoReg9BA c P) (htot : CValidRegT9BA Lc c P)
    (hv : CValidReg9BA L (.slet (.lam r.wk) c) P) (hv' : CValidReg9BA L r P) :
    PoolEqAt9BA (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTm9BA.slet (.lam r.wk) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seq9BA]
    congr 1
    funext a
    exact CTm9BA.den_wk r γ a
  rw [e] at s1 ⊢
  have eq := Pool.EquivSRev.discard_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    ((CTm9BA.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegT9BA.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAt9BA.proof_duplicate {L : LTyRD16 T.parts Γ l} {A : S.Ty} {P : CAssnD16 T Γ}
    {c : CTm9BA T Γ ξ (.arr A) .reg} (r : CTm9BA T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg9BA c P)
    (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg9BA L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTm9BA.slet (.lam (.slet (.lam r) c.wk)) c).den γ =
      Tree.bind (c.den γ) fun a => Tree.bind (c.den γ) fun b =>
        r.den (((γ, a), b) : I.env (A :: A :: Γ)) := by
    rw [den_seq9BA]
    congr 1
    funext a
    rw [den_seq9BA, CTm9BA.den_wk]
  have e' : (CTm9BA.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => r.den (((γ, a), a) : I.env (A :: A :: Γ)) := by
    rw [den_seq9BA]
    congr 1
    funext a
    rw [CTm9BA.den_subst₁, ModelD16.val_lg_z]
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivSRev.duplicate_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
    ((CTm9BA.supports_den c γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂9BA r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro γ q hq D hD hqD)
    s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAt9BA.proof_commuteRo {L : LTyRD16 T.parts Γ l} {A B : S.Ty} {P : CAssnD16 T Γ}
    {c₁ : CTm9BA T Γ ξ (.arr A) .reg} {c₂ : CTm9BA T Γ ξ (.arr B) .reg}
    (r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg)
    (hro₁ : CRoReg9BA c₁ P) (hro₂ : CRoReg9BA c₂ P)
    (hv : CValidReg9BA L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg9BA L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    PoolEqAt9BA (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := safeD_univD16 (hv γ q hq D hD hqD)
  have s2 := safeD_univD16 (hv' γ q hq D hD hqD)
  have e : (CTm9BA.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) fun b =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq9BA]
    congr 1
    funext a
    rw [den_seq9BA, CTm9BA.den_wk]
  have e' : (CTm9BA.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq9BA]
    congr 1
    funext b
    rw [den_seq9BA, CTm9BA.den_wk]
    congr 1
    funext a
    exact den_swap9BA r γ a b
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivSRev.commute_ro hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1)
    (ModelD16.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
    ((CTm9BA.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
    ((CTm9BA.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂9BA r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro₁ γ q hq D hD hqD)
    (hro₂ γ q hq D hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

end Laws

end Ref

end SSA
