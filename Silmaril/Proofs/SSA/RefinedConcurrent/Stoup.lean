module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Checked read-only invariants

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {μ ν : Mode} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

private theorem narrow_exit {A : CAssn T Γ} (h : Promises M A) : SubD (M.and A) M := by
  induction M with
  | top => exact .top
  | arr => exact .arr (fun δ _ hw => ⟨hw, h δ.1 δ.2 hw⟩) (Fx.le_refl _)
  | prod _ _ a b => exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem eliminate_ro {j : CJudg T 𝓔} (h : Checked Sg 𝓔 Ax j) :
    CDerOn Sg 𝓔 Ax (· ≠ .roInv) j := by
  induction h with
  | step hn h _ ih => exact (h.mono ih).toOn hn
  | ro A F δ _ h _ ih =>
    refine .thenReg (by decide) _
      (.frameReg (by decide) _ (.conseq (by decide) _ (.narrowReg (by decide) _ ih (narrow_exit h))
        ?_) F) δ
    exact fun _ _ p => p.1

theorem check_no_ro {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax (· ≠ .roInv) j) :
    Checked Sg 𝓔 Ax j := by
  refine CDerOn.induction_step (motive := Checked Sg 𝓔 Ax) ?_ h
  intro c i hc st
  exact .step hc st (fun _ x => x.2)

theorem subst_region (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {r : CTm T Γ k .reg} (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hr : Checked Sg 𝓔 Ax (.reg μ M r Q ε)) :
    CDer Sg 𝓔 Ax (.reg ν L (r.ssubst t) Q ε) :=
  (eliminate_ro hr).ssubst_reg_of_noRoInv hA (fun _ h => h) hm ht

theorem subst_label (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hs : Checked Sg 𝓔 Ax (.lab μ M s K)) :
    CDer Sg 𝓔 Ax (.lab ν L (s.ssubst t) K) :=
  (eliminate_ro hs).ssubst_lab_of_noRoInv hA (fun _ h => h) hm ht

theorem subst_eq_region (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {r r' : CTm T Γ k .reg} {δ : 𝓔.E Γ}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hr : Checked Sg 𝓔 Ax (.reg .part M r Q ε)) (hr' : Checked Sg 𝓔 Ax (.reg .part M r' Q δ))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDer Sg 𝓔 Ax (.eqReg b M r r' Q)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') Q) :=
  CDerOn.ssubst_eqReg_of_noRoInv hA (fun _ h => h) ht ht' (eliminate_ro hr) (eliminate_ro hr') et er

theorem subst_eq_label (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {m : S.LTy} {K : LTyR T.parts Γ m} {s s' : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hs : Checked Sg 𝓔 Ax (.lab .part M s K)) (hs' : Checked Sg 𝓔 Ax (.lab .part M s' K))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.ssubst_eqLab_of_noRoInv hA (fun _ h => h) ht ht' (eliminate_ro hs) (eliminate_ro hs') et es

end SSA.RefinedConcurrent.Proofs
