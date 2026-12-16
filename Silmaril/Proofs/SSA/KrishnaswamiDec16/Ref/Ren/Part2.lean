module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Ren.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : ModelD16 𝔸 S W}

namespace RTmD16

theorem proof_den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTmD16 I Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ)
  | _, _, _, _, .stoup, _, _ => rfl
  | _, _, _, _, .fst t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, .snd t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ]
  | _, _, _, _, .pair t s, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, .top, _, _ => rfl
  | _, _, _, _, .lam r, ρ, δ => by
      simp only [ren, den]
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .fix s t, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren s ρ δ]
  | _, _, _, _, .app t v, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, I.val_ren]
  | _, _, _, _, .let_ v r, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren r ρ.lift, I.val_ren, I.renEnv_lift]
  | _, _, _, _, .op f v r, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .letpair v r, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren r ρ.lift.lift, I.val_ren, I.renEnv_lift, I.renEnv_lift]
  | _, _, _, _, .case v r₁ r₂, ρ, δ => by
      simp only [ren, den]
      rw [I.val_ren]
      cases I.val v (I.renEnv ρ δ) with
      | inl a => simp only; rw [proof_den_ren r₁ ρ.lift, I.renEnv_lift]
      | inr b => simp only; rw [proof_den_ren r₂ ρ.lift, I.renEnv_lift]
  | _, _, _, _, .abort v, ρ, δ => (I.val v (I.renEnv ρ δ)).elim
  | _, _, _, .lab _, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, .reg, .slet t u, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren t ρ δ, proof_den_ren u ρ δ]
  | _, _, _, _, .inhale A P r, ρ, δ => by
      simp only [ren, den]
      rw [fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .exhale A P r, ρ, δ => by
      simp only [ren, den]
      rw [fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .observe A P r, ρ, δ => by
      simp only [ren, den]
      rw [fam_ren]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .new r, ρ, δ => by
      simp only [ren, den]
      congr 1
      funext a
      rw [proof_den_ren r ρ.lift, I.renEnv_lift]
  | _, _, _, _, .par r₁ r₂ r, ρ, δ => by
      simp only [ren, den]
      rw [proof_den_ren r₁ ρ δ, proof_den_ren r₂ ρ δ]
      congr 1
      funext p
      rw [proof_den_ren r ρ.lift.lift, I.renEnv_lift, I.renEnv_lift]

theorem proof_den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTmD16 I Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  rw [wk, proof_den_ren, I.renEnv_wk]

end RTmD16

section Ex

variable (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hI hW1

variable {Γ : Ctx S} {m : Mode} {ε : Fx} {l k : S.LTy} {L : LTyRD16 I Γ l} {A : S.Ty}

theorem ValidRegD16.proof_ex {r : RTmD16 I Γ l .reg} {P : AssnD16 I (A :: Γ)}
    (h : ValidRegD16 m L.wk r.wk P ε) : ValidRegD16 m L r P.ex ε := fun γ =>
  holdsL_exD16 hI hW1 (supp γ) (r.supports_den γ) (Pf := fun a => P.sat (γ, a))
    (fun π hπ a => by
      rw [← P.sat_smul]
      show P.sat (π • γ, π • a) = _
      rw [smul_eq_of_fixes_supp hπ])
    fun a => by
      have := h (γ, a)
      rw [RTmD16.proof_den_wk, LTyRD16.post_wk, LTyRD16.fx_wk, supp_consD16] at this
      exact this

theorem ValidLabD16.proof_ex {t : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I (A :: Γ) k}
    (h : ValidLabD16 m L.wk t.wk M) : ValidLabD16 m L t M.ex := fun γ e => by
  rw [LTyRD16.at_ex, LTyRD16.fx_ex]
  refine holdsL_exD16 hI hW1 (supp γ ∪ supp e) ((t.funSupports_den γ).apply e)
    (Pf := fun a => M.at (γ, a) e) (fun π hπ a => ?_) fun a => ?_
  · rw [← LTyRD16.at_smul]
    show M.at (π • γ, π • a) (π • e) = _
    rw [smul_eq_of_fixes_supp (x := γ) fun b hb => hπ b (by simp [hb]),
      smul_eq_of_fixes_supp (x := e) fun b hb => hπ b (by simp [hb])]
  · have := h (γ, a) e
    rw [RTmD16.proof_den_wk, LTyRD16.post_wk, LTyRD16.fx_wk, supp_consD16] at this
    exact this.monoD (by intro b; simp only [Finset.mem_union]; tauto)

end Ex

end Ref

end SSA
