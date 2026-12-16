module

public import Silmaril.SSA.ThreadS7.Defs
import Silmaril.SSA.ConcurrentSyntax.Thms

/-! # Recovering the input grade after independently typing a reduct

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.ThreadS7.Arguments

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

private theorem noReg : ¬ CRule.NoRoInv .eqEffectReg := fun h => h.2.1 rfl
private theorem noLab : ¬ CRule.NoRoInv .eqEffectLab := fun h => h.2.2 rfl

private theorem exactRight {r s : CTm T Γ l .reg} {δ : E.E Γ}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg μ L r P ε)) (g : CDer Sg E Ax (.reg μ L s P δ)) :
    CDer Sg E Ax (.reg μ L s P ε) :=
  .eqEffectReg μ g (.symmReg (.law law (fun _ t => t)
    (d.toMode_reg (.part μ)) (g.toMode_reg (.part μ)))) (d.toMode_reg (.part μ))

private theorem exactLeft {r s : CTm T Γ l .reg} {δ : E.E Γ}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg μ L s P ε)) (g : CDer Sg E Ax (.reg μ L r P δ)) :
    CDer Sg E Ax (.reg μ L r P ε) :=
  .eqEffectReg μ g (.law law (fun _ t => t)
    (g.toMode_reg (.part μ)) (d.toMode_reg (.part μ))) (d.toMode_reg (.part μ))

theorem arrow_beta {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    (bound : E.WkBound) (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    CDer Sg E Ax (.reg μ L (r.subst₁ v) P ε) := by
  obtain ⟨_, g, _⟩ := d.arr_beta CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab bound
  have src := d.toCDer.toMode_reg (.part μ)
  exact .eqEffectReg μ g.toCDer (.symmReg (.arrBeta src (g.toCDer.toMode_reg (.part μ)))) src

theorem inhale_to_new {r : CTm T (.base I.loc :: Γ) l .reg} (names : Function.Surjective I.ofName)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale (.base I.loc) Assn.emp r) P ε)) :
    CDer Sg E Ax (.reg μ L (.new r) P ε) := by
  have body := d.inhale_inv' CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
  rw [Std.liftA_emp, Std.emp_star] at body
  exact exactLeft (.newInhale r names) d.toCDer (.new μ (.conseq μ body.toCDer (fun _ _ h => h.1)))

theorem new_discard_expand {r : CTm T Γ l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new r.wk) P ε) := by
  have body := d.wk_typing (CRule.noRoInv_of_isGen _ rfl) noReg noLab trivial (.base I.loc)
  exact exactLeft (.newDiscard r) d.toCDer (.new μ (.conseq μ body.toCDer (fun _ _ h => h.1)))

theorem inhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) := by
  have g := d.inhale_inhale CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq hr
  exact exactRight (.inhaleInhale r) d.toCDer g.toCDer

theorem exhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) := by
  have g := d.exhale_exhale env CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab (by simp [CRule.NoRoInv]) hq hr
  exact exactRight (.exhaleExhale r hq hr) d.toCDer g.toCDer

theorem new_inhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (hq : μ = .tot → Q.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P ε) := by
  have g := d.new_comm_inhale CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq
  exact exactRight (.newCommInhale r) d.toCDer g.toCDer

theorem new_exhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (env : E.LeEnv) (hq : ∀ γ, (Q.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P ε) := by
  have g := d.new_comm_exhale env CRule.noRoInv_of_isGen CRule.not_noRoInv noReg noLab
    (by simp [CRule.NoRoInv]) (by simp [CRule.NoRoInv]) hq
  exact exactRight (.newCommExhale r hq) d.toCDer g.toCDer

private theorem twice {p : S.CTy} (t : CTm T (B :: A :: Γ) l p) :
    (t.ren Ren.swap).ren Ren.swap = t := by
  have h : (Ren.swap (Γ := Γ) (A := A) (B := B)).comp Ren.swap = Ren.id _ := by
    funext C x
    cases x with
    | z => rfl
    | s y => cases y <;> rfl
  rw [CTm.ren_ren, h, ← CTm.subst_ofRen]
  exact ConcurrentSyntax.subst_id t

theorem inhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (hq : μ = .tot → Q.Avail) (hr : μ = .tot → R.Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε) := by
  have g := inhale_exchange hr hq d
  rwa [twice] at g

theorem exhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε) := by
  have g := exhale_exchange env hr hq d
  rwa [twice] at g

end SSA.ThreadS7.Arguments
