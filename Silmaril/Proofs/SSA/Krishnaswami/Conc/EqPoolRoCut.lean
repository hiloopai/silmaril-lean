module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCut.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem PoolEqAt.proof_discard {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {Lc : LTyR T.parts Γ (.arr A)} {c : CTm T Γ (.arr A) .reg} (r : CTm T Γ l .reg)
    (hro : CRoReg c P) (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    PoolEqAt (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  have e : (CTm.slet (.lam r.wk) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seq]
    congr 1
    funext a
    exact CTm.den_wk r γ a
  rw [e] at s1 ⊢
  have eq := Pool.EquivS.discard_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul hqD
    ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegT.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAt.proof_duplicate {L : LTyR T.parts Γ l} {A : S.Ty} {P : CAssn T Γ}
    {c : CTm T Γ (.arr A) .reg} (r : CTm T (A :: A :: Γ) l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  have e : (CTm.slet (.lam (.slet (.lam r) c.wk)) c).den γ =
      Tree.bind (c.den γ) fun a => Tree.bind (c.den γ) fun b =>
        r.den (((γ, a), b) : I.env (A :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext a
    rw [den_seq, CTm.den_wk]
  have e' : (CTm.slet (.lam (r.subst₁ (.var .z))) c).den γ =
      Tree.bind (c.den γ) fun a => r.den (((γ, a), a) : I.env (A :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext a
    rw [CTm.den_subst₁, val_var_z]
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivS.duplicate_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
    ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro γ q hq D hD hqD)
    s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

theorem PoolEqAt.proof_commuteRo {L : LTyR T.parts Γ l} {A B : S.Ty} {P : CAssn T Γ}
    {c₁ : CTm T Γ (.arr A) .reg} {c₂ : CTm T Γ (.arr B) .reg} (r : CTm T (B :: A :: Γ) l .reg)
    (hro₁ : CRoReg c₁ P) (hro₂ : CRoReg c₂ P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    PoolEqAt (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := safeD_univ (hv γ q hq D hD hqD)
  have s2 := safeD_univ (hv' γ q hq D hD hqD)
  have e : (CTm.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) fun b =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext a
    rw [den_seq, CTm.den_wk]
  have e' : (CTm.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext b
    rw [den_seq, CTm.den_wk]
    congr 1
    funext a
    exact den_swap r γ a b
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have eq := Pool.EquivS.commute_ro hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
    (Model.mt_persAct hL hW1) T.sem_smul hqD
    (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
    ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
    ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
    (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD) (hro₁ γ q hq D hD hqD)
    (hro₂ γ q hq D hD hqD) s1 s2
  exact ⟨eq.1.shows, eq.2.shows⟩

end Laws

end Ref

end SSA
