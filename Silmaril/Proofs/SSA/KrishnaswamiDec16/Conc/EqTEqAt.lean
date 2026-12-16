module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqAt.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}

include hE hI hW1

theorem AgreeAtD16.proof_teqAt {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : AgreeAtD16 s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : TEqAtD16 L s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  exact Machine.TEqRev.thrF_bind (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (monotone_namesPostD16 _) monotone_const hqD ha ha' hk s1 s2
    (hag (Machine.SafeDRev.thrF_of_bind ha s1) (Machine.SafeDRev.thrF_of_bind ha' s2))

variable (hL : ∀ a, I.mach.LocalAct a)

include hL

theorem proof_teqAt_discardD16 {A : S.Ty} {P : CAssnD16 T Γ} {Lc : LTyRD16 T.parts Γ (.arr A)}
    {c : CTmD16 T Γ (.arr A) .reg} (r : CTmD16 T Γ l .reg) (hro : CRoRegD16 c P)
    (htot : CValidRegTD16 Lc c P)
    (hv : CValidRegD16 L (.slet (.lam r.wk) c) P) (hv' : CValidRegD16 L r P) :
    TEqAtD16 L (.slet (.lam r.wk) c) r P := fun γ q hq D hD hqD => by
  have s1 := (hv γ q hq D hD hqD).names hE hW1 hD hqD
  have s2 := (hv' γ q hq D hD hqD).names hE hW1 hD hqD
  have e : (CTmD16.slet (.lam r.wk) c).den γ = Tree.bind (c.den γ) fun _ => r.den γ := by
    rw [den_seqD16]
    congr 1
    funext a
    exact CTmD16.den_wk r γ a
  rw [e] at s1 ⊢
  exact Machine.TEqRev.discard_ro (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (ModelD16.mt_persAct hL hW1) (monotone_namesPostD16 _) monotone_const hqD
    ((CTmD16.supports_den c γ).mono (Finset.coe_subset.2 hD)) (hro γ q hq D hD hqD)
    (CValidRegTD16.not_diverges_cut hE hI hW1 htot hq hD hqD) s1 s2

theorem proof_teqAt_duplicateD16 {A : S.Ty} {P : CAssnD16 T Γ} {c : CTmD16 T Γ (.arr A) .reg}
    (r : CTmD16 T (A :: A :: Γ) l .reg) (hro : CRoRegD16 c P)
    (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) P)
    (hv' : CValidRegD16 L (.slet (.lam (r.subst₁ (.var .z))) c) P) :
    TEqAtD16 L (.slet (.lam (.slet (.lam r) c.wk)) c) (.slet (.lam (r.subst₁ (.var .z))) c) P :=
  fun γ q hq D hD hqD => by
  have s1 := hv γ q hq D hD hqD
  have s2 := hv' γ q hq D hD hqD
  have n1 := s1.names hE hW1 hD hqD
  have n2 := s2.names hE hW1 hD hqD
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
  unfold SafeAtD16 at s1 s2
  rw [e] at s1 n1 ⊢
  rw [e'] at s2 n2 ⊢
  have hMt := ModelD16.mt_equivariant (W := W) hE
  have hNi := ModelD16.mt_noInvent hI hW1
  exact Machine.TEqRev.forget hMt hNi hW1 T.sem_smul (monotone_namesPostD16 _) monotone_const hqD
    (Machine.TEqRev.duplicate_ro hMt hNi hW1 (ModelD16.mt_persAct hL hW1) T.sem_smul
      (supports_mono hD (supports_postDD16 L γ q.2)) (supports_emptyPartsD16 _)
      hqD (r := fun a b => r.den (((γ, a), b) : I.env (A :: A :: Γ)))
      ((CTmD16.supports_den c γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂D16 r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hro γ q hq D hD hqD) s1 s2) n1 n2

theorem proof_teqAt_commuteRoD16 {A B : S.Ty} {P : CAssnD16 T Γ} {c₁ : CTmD16 T Γ (.arr A) .reg}
    {c₂ : CTmD16 T Γ (.arr B) .reg} (r : CTmD16 T (B :: A :: Γ) l .reg) (hro₁ : CRoRegD16 c₁ P)
    (hro₂ : CRoRegD16 c₂ P) (hv : CValidRegD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁) P)
    (hv' : CValidRegD16 L (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P) :
    TEqAtD16 L (.slet (.lam (.slet (.lam r) c₂.wk)) c₁)
      (.slet (.lam (.slet (.lam (r.ren Ren.swap)) c₁.wk)) c₂) P := fun γ q hq D hD hqD => by
  have s1 := hv γ q hq D hD hqD
  have s2 := hv' γ q hq D hD hqD
  have n1 := s1.names hE hW1 hD hqD
  have n2 := s2.names hE hW1 hD hqD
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
  unfold SafeAtD16 at s1 s2
  rw [e] at s1 n1 ⊢
  rw [e'] at s2 n2 ⊢
  have hMt := ModelD16.mt_equivariant (W := W) hE
  have hNi := ModelD16.mt_noInvent hI hW1
  exact Machine.TEqRev.forget hMt hNi hW1 T.sem_smul (monotone_namesPostD16 _) monotone_const hqD
    (Machine.TEqRev.commute_ro hMt hNi hW1 (ModelD16.mt_persAct hL hW1) T.sem_smul
      (supports_mono hD (supports_postDD16 L γ q.2)) (supports_emptyPartsD16 _)
      hqD (r := fun a b => r.den (((γ, a), b) : I.env (B :: A :: Γ)))
      ((CTmD16.supports_den c₁ γ).mono (Finset.coe_subset.2 hD))
      ((CTmD16.supports_den c₂ γ).mono (Finset.coe_subset.2 hD))
      (funSupports_ccont₂D16 r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD)
      (hro₁ γ q hq D hD hqD) (hro₂ γ q hq D hD hqD) s1 s2) n1 n2

end Laws

end Ref

end SSA
