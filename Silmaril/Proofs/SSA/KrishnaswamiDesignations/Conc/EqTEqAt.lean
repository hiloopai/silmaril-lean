module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqAt.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}

include hE hI hW1

theorem _root_.SSA.Designated.SC.AgreeAt.proof_teqAt {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAt s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  exact Machine.TEqRev.thrF_bind (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (monotone_namesPost _) monotone_const hqD ha ha' hk s1 s2
    (hag (Machine.SafeDRev.thrF_of_bind ha s1) (Machine.SafeDRev.thrF_of_bind ha' s2))

variable (hL : ∀ a, I.mach.LocalAct a)

include hL

theorem proof_teqAt_discard {A : S.Ty} {P : CAssn T Γ} {Lc : LTyR T.parts Γ (.arr A)}
    {c : CTm T Γ ξ (.arr A) .reg} (r : CTm T Γ ξ l .reg) (hro : CRoReg c P)
    (htot : CValidRegT Lc c P)
    (hv : CValidReg L (.slet (.lam r.wk) c) P) (hv' : CValidReg L r P) :
    TEqAt L (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  have e : (CTm.slet (.lam r.wk) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seq]
    congr 1
    funext a
    exact CTm.den_wk r γ a
  rw [e] at s1 ⊢
  exact Machine.TEqRev.discard_ro (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (Model.mt_persAct hL hW1) (monotone_namesPost _) monotone_const hqD
    ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegT.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2

theorem proof_teqAt_duplicate {A : S.Ty} {P : CAssn T Γ} {c : CTm T Γ ξ (.arr A) .reg}
    (r : CTm T (A :: A :: Γ) ξ.c.c l .reg) (hro : CRoReg c P)
    (hv : CValidReg L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidReg L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    TEqAt L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := hv γ q hq D hD hqD
  have s2 := hv' γ q hq D hD hqD
  have n1 := s1.names hE hW1 hD hqD
  have n2 := s2.names hE hW1 hD hqD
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
    rw [CTm.den_subst₁, Interpretation.val_lg_z]
  unfold SC.SafeAt at s1 s2
  rw [e] at s1 n1 ⊢
  rw [e'] at s2 n2 ⊢
  have hMt := Model.mt_equivariant (W := W) hE
  have hNi := Model.mt_noInvent hI hW1
  exact Machine.TEqRev.forget hMt hNi hW1 T.sem_smul (monotone_namesPost _) monotone_const hqD
    (Machine.TEqRev.duplicate_ro hMt hNi hW1 (Model.mt_persAct hL hW1) T.sem_smul
      (supports_mono hD (supports_postD L γ q.2)) (supports_emptyParts _)
      hqD (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
      ((CTm.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hro γ q hq D hD hqD) s1 s2) n1 n2

theorem proof_teqAt_commuteRo {A B : S.Ty} {P : CAssn T Γ} {c₁ : CTm T Γ ξ (.arr A) .reg}
    {c₂ : CTm T Γ ξ (.arr B) .reg} (r : CTm T (B :: A :: Γ) ξ.c.c l .reg) (hro₁ : CRoReg c₁ P)
    (hro₂ : CRoReg c₂ P) (hv : CValidReg L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidReg L (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P) :
    TEqAt L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := hv γ q hq D hD hqD
  have s2 := hv' γ q hq D hD hqD
  have n1 := s1.names hE hW1 hD hqD
  have n2 := s2.names hE hW1 hD hqD
  have e : (CTm.slet (.lam (.slet (.lam r) c₂.wk)) c₁).den γ =
      Tree.bind (c₁.den γ) fun a => Tree.bind (c₂.den γ) fun b =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext a
    rw [den_seq, CTm.den_wk]
  have e' : (CTm.slet (.lam (.slet (.lam (r.ren MRen.swap9BA)) c₁.wk)) c₂).den γ =
      Tree.bind (c₂.den γ) fun b => Tree.bind (c₁.den γ) fun a =>
        r.den (((γ, a), b) : I.env (B :: A :: Γ)) := by
    rw [den_seq]
    congr 1
    funext b
    rw [den_seq, CTm.den_wk]
    congr 1
    funext a
    exact den_swap r γ a b
  unfold SC.SafeAt at s1 s2
  rw [e] at s1 n1 ⊢
  rw [e'] at s2 n2 ⊢
  have hMt := Model.mt_equivariant (W := W) hE
  have hNi := Model.mt_noInvent hI hW1
  exact Machine.TEqRev.forget hMt hNi hW1 T.sem_smul (monotone_namesPost _) monotone_const hqD
    (Machine.TEqRev.commute_ro hMt hNi hW1 (Model.mt_persAct hL hW1) T.sem_smul
      (supports_mono hD (supports_postD L γ q.2)) (supports_emptyParts _)
      hqD (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
      ((CTm.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
      ((CTm.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hro₁ γ q hq D hD hqD) (hro₂ γ q hq D hD hqD) s1 s2) n1 n2

end Laws

end Ref

end SSA.Designated
