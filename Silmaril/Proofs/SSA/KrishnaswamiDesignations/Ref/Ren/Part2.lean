module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Ren.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Interpretation 𝔸 𝒟 W}

namespace RTm

variable {I : Model 𝔸 𝒟 W}

theorem proof_den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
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

theorem proof_den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I♭ Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  rw [wk, proof_den_ren, I.renEnv_wk]

end RTm

variable {I : Model 𝔸 𝒟 W}

section Ex

variable (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hI hW1

variable {Γ : Ctx S} {m : Mode} {ε : Fx} {l k : S.LTy} {L : LTyR I♭ Γ l} {A : S.Ty}

theorem ValidReg.proof_ex {r : RTm I♭ Γ l .reg} {P : Assn I♭ (A :: Γ)}
    (h : ValidReg m L.wk r.wk P ε) : ValidReg m L r P.ex ε := fun γ =>
  holdsL_ex hI hW1 (supp γ) (r.supports_den γ) (Pf := fun a => P.sat (γ, a))
    (fun π hπ a => by
      rw [← P.sat_smul]
      show P.sat (π • γ, π • a) = _
      rw [smul_eq_of_fixes_supp hπ])
    fun a => by
      have := h (γ, a)
      rw [RTm.proof_den_wk, LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
      exact this

theorem ValidLab.proof_ex {t : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ (A :: Γ) k}
    (h : ValidLab m L.wk t.wk M) : ValidLab m L t M.ex := fun γ e => by
  rw [LTyR.at_ex, LTyR.fx_ex]
  refine holdsL_ex hI hW1 (supp γ ∪ supp e) ((t.funSupports_den γ).apply e)
    (Pf := fun a => M.at (γ, a) e) (fun π hπ a => ?_) fun a => ?_
  · rw [← LTyR.at_smul]
    show M.at (π • γ, π • a) (π • e) = _
    rw [smul_eq_of_fixes_supp (x := γ) fun b hb => hπ b (by simp [hb]),
      smul_eq_of_fixes_supp (x := e) fun b hb => hπ b (by simp [hb])]
  · have := h (γ, a) e
    rw [RTm.proof_den_wk, LTyR.post_wk, LTyR.fx_wk, supp_cons] at this
    exact this.monoD (by intro b; simp only [Finset.mem_union]; tauto)

end Ex

end Ref

end SSA.Designated
