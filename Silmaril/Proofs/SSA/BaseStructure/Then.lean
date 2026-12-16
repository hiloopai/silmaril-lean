module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules

/-!
# S13 for base derivations

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- The first half of what (S13) says of a judgement. -/
theorem original {R : Rule → Prop} {j : Judg I 𝓔} (h : ThenOK Sg R j) :
    On Sg 𝓔 R j := by
  cases j with
  | reg μ L r P ε => exact h.1
  | lab μ L t M => exact h.1
  | eqReg L r r' P => exact h
  | eqLab L t t' M => exact h

/-- A rule of `R` that is not `then`. -/
local macro "ok " h:ident : term =>
  `((Or.inl ⟨$h, by decide, by decide⟩ : Rule.NoThen _ _))

/-- `sub-effect` -/
local macro "se" : term => `((Or.inr (Or.inl rfl) : Rule.NoThen _ Rule.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem thenOK {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : ThenOK Sg (Rule.NoThen R) j := by
  -- a premise under a binder, with `δ` weakened
  have wk1 : ∀ {Γ : Ctx S} {A : S.Ty} {l : S.LTy} {L : LTyR I Γ l} {μ : Mode}
      {r : RTm I (A :: Γ) l .reg} {P : Assn I (A :: Γ)} {ε : 𝓔.E Γ},
      (∀ δ' : 𝓔.E (A :: Γ), On Sg 𝓔 (Rule.NoThen R)
        (.reg μ (L.wk.seq (𝓔.fx δ')) r P (𝓔.seq (𝓔.wk ε) δ'))) →
      ∀ δ : 𝓔.E Γ, On Sg 𝓔 (Rule.NoThen R)
        (.reg μ (L.seq (𝓔.fx δ)).wk r P (𝓔.wk (𝓔.seq ε δ))) := fun ih δ => by
    have h := ih (𝓔.wk δ)
    rwa [f.fx_wk_eq, ← LTyR.seq_wk, f.wk_seq] at h
  induction h with
  | stoup hc => exact ⟨.stoup (ok hc), fun _ => .stoup (ok hc)⟩
  | fst hc _ ih => exact ⟨.fst (ok hc) ih.1, fun δ => .fst (ok hc) (ih.2 δ)⟩
  | snd hc _ ih => exact ⟨.snd (ok hc) ih.1, fun δ => .snd (ok hc) (ih.2 δ)⟩
  | pair hc _ _ ih ih' =>
    exact ⟨.pair (ok hc) ih.1 ih'.1, fun δ => .pair (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | top hc => exact ⟨.top (ok hc), fun _ => .top (ok hc)⟩
  | lam hc _ ih =>
    refine ⟨.lam (ok hc) ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [f.fx_wk_eq, ← LTyR.seq_wk] at h
    have h' := On.lam (ok hc) h
    rw [f.fx_seq_eq, f.fx_wk_eq] at h'
    exact h'
  | fix hc _ _ ih ih' =>
    exact ⟨.fix (ok hc) ih.1 ih'.1, fun δ => .fix (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | fixTotal hc ρ hρ hwf _ _ ih ih' =>
    refine ⟨.fixTotal (ok hc) ρ hρ hwf ih.1 ih'.1, fun δ => ?_⟩
    have h := ih'.2 (𝓔.wk δ)
    rw [f.fx_wk_eq, LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at h
    rw [LTyR.ex_seq]
    exact .fixTotal (ok hc) ρ hρ hwf (ih.2 δ) h
  | forgetLab hc _ ih =>
    exact ⟨.forgetLab (ok hc) ih.1, fun δ => .forgetLab (ok hc) (ih.2 δ)⟩
  | sletLab hc _ _ ih ih' =>
    exact ⟨.sletLab (ok hc) ih.1 ih'.1, fun δ => .sletLab (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | subLab hc _ hM ih =>
    exact ⟨.subLab (ok hc) ih.1 hM, fun δ => .subLab (ok hc) (ih.2 δ) (hM.seq_mono _)⟩
  | narrowLab hc _ hL ih =>
    exact ⟨.narrowLab (ok hc) ih.1 hL, fun δ => .narrowLab (ok hc) (ih.2 δ) (hL.seq_mono _)⟩
  | meet hc _ _ ih ih' =>
    refine ⟨.meet (ok hc) ih.1 ih'.1, fun δ => ?_⟩
    rw [LTyR.meet_seq]
    exact .meet (ok hc) (ih.2 δ) (ih'.2 δ)
  | frameLab hc _ F ih =>
    refine ⟨.frameLab (ok hc) ih.1 F, fun δ => ?_⟩
    rw [← LTyR.seq_star, ← LTyR.seq_star]
    exact .frameLab (ok hc) (ih.2 δ) F
  | exLab hc _ ih =>
    refine ⟨.exLab (ok hc) ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [f.fx_wk_eq, ← LTyR.seq_wk] at h
    rw [LTyR.ex_seq]
    exact .exLab (ok hc) h
  | app hc _ v hφ ih =>
    exact ⟨.app (ok hc) ih.1 v hφ, fun δ => .app (ok hc) (ih.2 δ) v
      ((Fx.both_le_both hφ _).trans (𝓔.fx_seq _ _))⟩
  | let_ hc _ ih =>
    exact ⟨.let_ (ok hc) ih.1, fun δ => .let_ (ok hc) (wk1 ih.2 δ)⟩
  | letpair hc _ ih =>
    refine ⟨.letpair (ok hc) ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .letpair (ok hc) h
  | case hc _ _ ih ih' =>
    exact ⟨.case (ok hc) ih.1 ih'.1, fun δ => .subEffectReg se
      (.case (ok hc) (wk1 ih.2 δ) (wk1 ih'.2 δ)) (f.join_seq_le _ _ _ _)⟩
  | abort hc v =>
    exact ⟨.abort (ok hc) v, fun δ => .subEffectReg se (.abort (ok hc) v) (f.one_le_seq _ δ)⟩
  | sletReg hc _ _ ih ih' =>
    exact ⟨.sletReg (ok hc) ih.1 ih'.1, fun δ => .sletReg (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | conseq hc _ hP ih =>
    exact ⟨.conseq (ok hc) ih.1 hP, fun δ => .conseq (ok hc) (ih.2 δ) hP⟩
  | narrowReg hc _ hL ih =>
    exact ⟨.narrowReg (ok hc) ih.1 hL, fun δ => .narrowReg (ok hc) (ih.2 δ) (hL.seq_mono _)⟩
  | or hc _ _ ih ih' =>
    exact ⟨.or (ok hc) ih.1 ih'.1, fun δ => .or (ok hc) (ih.2 δ) (ih'.2 δ)⟩
  | bot hc =>
    exact ⟨.bot (ok hc), fun δ => .subEffectReg se (.bot (ok hc)) (f.one_le_seq _ δ)⟩
  | frameReg hc _ F ih =>
    refine ⟨.frameReg (ok hc) ih.1 F, fun δ => ?_⟩
    rw [← LTyR.seq_star]
    exact .frameReg (ok hc) (ih.2 δ) F
  | exReg hc _ ih =>
    exact ⟨.exReg (ok hc) ih.1, fun δ => .exReg (ok hc) (wk1 ih.2 δ)⟩
  | forgetReg hc _ ih =>
    exact ⟨.forgetReg (ok hc) ih.1, fun δ => .forgetReg (ok hc) (ih.2 δ)⟩
  | op hc v e _ ih =>
    exact ⟨.op (ok hc) v e ih.1, fun δ => .subEffectReg se
      (.op (ok hc) v e (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | opFresh hc v e hf _ ih =>
    exact ⟨.opFresh (ok hc) v e hf ih.1, fun δ => .subEffectReg se
      (.opFresh (ok hc) v e hf (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | inhale hc _ ih =>
    exact ⟨.inhale (ok hc) ih.1, fun δ => .subEffectReg se
      (.inhale (ok hc) (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | inhaleTotal hc hav _ ih =>
    exact ⟨.inhaleTotal (ok hc) hav ih.1, fun δ => .subEffectReg se
      (.inhaleTotal (ok hc) hav (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | exhale hc e hd _ ih =>
    exact ⟨.exhale (ok hc) e hd ih.1, fun δ => .subEffectReg se
      (.exhale (ok hc) e hd (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | observe hc e hf _ ih =>
    exact ⟨.observe (ok hc) e hf ih.1, fun δ => .subEffectReg se
      (.observe (ok hc) e hf (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | new hc _ ih =>
    exact ⟨.new (ok hc) ih.1, fun δ => .subEffectReg se
      (.new (ok hc) (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | par hc _ _ ht ht' _ ih₁ ih₂ ih =>
    refine ⟨.par (ok hc) ih₁.1 ih₂.1 ht ht' ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg se (.subEffectReg se (.par (ok hc) ih₁.1 ih₂.1 ht ht' h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | refillTotal hc e hd ha _ ih =>
    refine ⟨.refillTotal (ok hc) e hd ha ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg se (.subEffectReg se (.refillTotal (ok hc) e hd ha h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | newInhaleTotal hc ha _ ih =>
    refine ⟨.newInhaleTotal (ok hc) ha ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg se (.subEffectReg se (.newInhaleTotal (ok hc) ha h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | subEffectReg hc _ hle ih =>
    exact ⟨.subEffectReg (ok hc) ih.1 hle, fun δ =>
      .subEffectReg (ok hc) (ih.2 δ) (f.seq_mono_left hle δ)⟩
  | thenReg _ _ δ₀ ih =>
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyR.seq_seq, ← f.fx_seq_eq]
    exact .subEffectReg se (ih.2 (𝓔.seq δ₀ δ)) (f.seq_assoc _ _ _ _)
  | @thenLab hc _ Γ _ _ _ _ _ _ φ ih =>
    obtain ⟨δ₀, rfl⟩ := rep hc Γ φ
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyR.seq_seq, LTyR.seq_seq, ← f.fx_seq_eq]
    exact ih.2 (𝓔.seq δ₀ δ)
  | roInv hc _ hro F' F δ₀ ih =>
    refine ⟨.roInv (ok hc) ih.1 hro F' F δ₀, fun δ => ?_⟩
    rw [LTyR.seq_seq, ← f.fx_seq_eq]
    exact .subEffectReg se (.roInv (ok hc) ih.1 hro F' F (𝓔.seq δ₀ δ)) (f.seq_assoc _ _ _ _)

  | eqEffectReg hc _ _ _ ih ihe ih' =>
    refine ⟨.eqEffectReg (ok hc) ih.1 ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectReg (ok hc) (ih.2 δ)
      (.effEq (Or.inr (Or.inr ⟨Or.inl hc, Or.inl rfl⟩)) ihe (LTyR.set_seq _ _ _).symm) (ih'.2 δ)
  | eqEffectLab hc _ hM _ _ ih ihe ih' =>
    refine ⟨.eqEffectLab (ok hc) ih.1 hM ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectLab (ok hc) (ih.2 δ) (by rw [LTyR.set_seq, LTyR.set_seq, hM])
      (.effEqLab (Or.inr (Or.inr ⟨Or.inr hc, Or.inr rfl⟩)) ihe (LTyR.set_seq _ _ _).symm
        (LTyR.set_seq _ _ _).symm) (ih'.2 δ)
  | _ =>
    -- an equation rule: the same rule, from the first halves of the premises
    rule_by_tag SSA.BaseStructure.On <;> first
      | assumption
      | exact And.left (by assumption)
      | exact Or.inl ⟨by assumption, by decide, by decide⟩

/-- Eliminate both then rules throughout a base derivation. -/
theorem noThen {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoThen R) j :=
  original (thenOK f rep h)

/-- S13 for the unrestricted base judgment. -/
theorem der_iff_noThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j := by
  refine ⟨fun h => mono (noThen f (fun _ => rep) (toOn h)) ?_, toDer⟩
  rintro c (hc | rfl | ⟨_, rfl | rfl⟩)
  · exact hc.2
  all_goals exact ⟨by decide, by decide⟩

end SSA.BaseStructure.Proofs
