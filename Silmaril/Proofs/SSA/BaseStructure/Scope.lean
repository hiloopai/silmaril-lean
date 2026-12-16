module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules

/-!
# Sequencing on the active stoup

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- The local restriction never adds a base typing. -/
theorem scoped_der {suffix : Prop} {j : Judg I 𝓔} (h : Scoped Sg 𝓔 suffix j) : Der Sg 𝓔 j := by
  induction h <;> rule_by_tag SSA.Ref.Der <;> assumption

/-- Global exclusion of `roInv` implies the local restriction. -/
theorem on_scoped {R : Rule → Prop} (hn : ¬ R .roInv) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : AtStoup Sg True j := by
  induction h with
  | roInv hc => exact (hn hc).elim
  | _ =>
    first
    | rule_by_tag SSA.BaseStructure.Scoped <;> first | assumption | exact toDer ‹_› | trivial
    | rule_by_tag SSA.Ref.Der <;> first | assumption | exact toDer ‹_›

/-- S13 with the same local stoup restriction as S4. -/
theorem scopedThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 True j) : ScopedThen Sg j := by
  -- a premise under a binder, with `δ` weakened
  have wk1 : ∀ {Γ : Ctx S} {A : S.Ty} {l : S.LTy} {L : LTyR I Γ l} {μ : Mode}
      {r : RTm I (A :: Γ) l .reg} {P : Assn I (A :: Γ)} {ε : 𝓔.E Γ},
      (∀ δ' : 𝓔.E (A :: Γ), Scoped Sg 𝓔 False
        (.reg μ (L.wk.seq (𝓔.fx δ')) r P (𝓔.seq (𝓔.wk ε) δ'))) →
      ∀ δ : 𝓔.E Γ, Scoped Sg 𝓔 False
        (.reg μ (L.seq (𝓔.fx δ)).wk r P (𝓔.wk (𝓔.seq ε δ))) := fun ih δ => by
    have h := ih (𝓔.wk δ)
    rwa [f.fx_wk_eq, ← LTyR.seq_wk, f.wk_seq] at h
  induction h with
  | stoup => exact ⟨.stoup, fun _ => .stoup⟩
  | fst _ ih => exact ⟨.fst ih.1, fun δ => .fst (ih.2 δ)⟩
  | snd _ ih => exact ⟨.snd ih.1, fun δ => .snd (ih.2 δ)⟩
  | pair _ _ ih ih' =>
    exact ⟨.pair ih.1 ih'.1, fun δ => .pair (ih.2 δ) (ih'.2 δ)⟩
  | top => exact ⟨.top, fun _ => .top⟩
  | lam _ ih =>
    refine ⟨.lam ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [f.fx_wk_eq, ← LTyR.seq_wk] at h
    have h' := Scoped.lam h
    rw [f.fx_seq_eq, f.fx_wk_eq] at h'
    exact h'
  | fix _ hb ih =>
    exact ⟨.fix ih.1 hb, fun δ => .fix (ih.2 δ) (.thenLab hb (𝓔.fx δ))⟩
  | fixTotal ρ hρ hwf _ hb ih =>
    refine ⟨.fixTotal ρ hρ hwf ih.1 hb, fun δ => ?_⟩
    have h := Der.thenLab hb (𝓔.fx δ)
    rw [LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at h
    rw [LTyR.ex_seq]
    exact .fixTotal ρ hρ hwf (ih.2 δ) h
  | forgetLab _ ih =>
    exact ⟨.forgetLab ih.1, fun δ => .forgetLab (ih.2 δ)⟩
  | sletLab _ hb ih =>
    exact ⟨.sletLab ih.1 hb, fun δ => .sletLab (ih.2 δ) (.thenLab hb (𝓔.fx δ))⟩
  | subLab _ hM ih =>
    exact ⟨.subLab ih.1 hM, fun δ => .subLab (ih.2 δ) (hM.seq_mono _)⟩
  | narrowLab _ hL ih =>
    exact ⟨.narrowLab ih.1 hL, fun δ => .narrowLab (ih.2 δ) (hL.seq_mono _)⟩
  | meet _ _ ih ih' =>
    refine ⟨.meet ih.1 ih'.1, fun δ => ?_⟩
    rw [LTyR.meet_seq]
    exact .meet (ih.2 δ) (ih'.2 δ)
  | frameLab _ F ih =>
    refine ⟨.frameLab ih.1 F, fun δ => ?_⟩
    rw [← LTyR.seq_star, ← LTyR.seq_star]
    exact .frameLab (ih.2 δ) F
  | exLab _ ih =>
    refine ⟨.exLab ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk δ)
    rw [f.fx_wk_eq, ← LTyR.seq_wk] at h
    rw [LTyR.ex_seq]
    exact .exLab h
  | app _ v hφ ih =>
    exact ⟨.app ih.1 v hφ, fun δ => .app (ih.2 δ) v
      ((Fx.both_le_both hφ _).trans (𝓔.fx_seq _ _))⟩
  | let_ _ ih =>
    exact ⟨.let_ ih.1, fun δ => .let_ (wk1 ih.2 δ)⟩
  | letpair _ ih =>
    refine ⟨.letpair ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .letpair h
  | case _ _ ih ih' =>
    exact ⟨.case ih.1 ih'.1, fun δ => .subEffectReg
      (.case (wk1 ih.2 δ) (wk1 ih'.2 δ)) (f.join_seq_le _ _ _ _)⟩
  | abort v =>
    exact ⟨.abort v, fun δ => .subEffectReg (.abort v) (f.one_le_seq _ δ)⟩
  | sletReg _ hb ih =>
    exact ⟨.sletReg ih.1 hb, fun δ => .sletReg (ih.2 δ) (.thenReg hb δ)⟩
  | conseq _ hP ih =>
    exact ⟨.conseq ih.1 hP, fun δ => .conseq (ih.2 δ) hP⟩
  | narrowReg _ hL ih =>
    exact ⟨.narrowReg ih.1 hL, fun δ => .narrowReg (ih.2 δ) (hL.seq_mono _)⟩
  | or _ _ ih ih' =>
    exact ⟨.or ih.1 ih'.1, fun δ => .or (ih.2 δ) (ih'.2 δ)⟩
  | bot =>
    exact ⟨.bot, fun δ => .subEffectReg (.bot) (f.one_le_seq _ δ)⟩
  | frameReg _ F ih =>
    refine ⟨.frameReg ih.1 F, fun δ => ?_⟩
    rw [← LTyR.seq_star]
    exact .frameReg (ih.2 δ) F
  | exReg _ ih =>
    exact ⟨.exReg ih.1, fun δ => .exReg (wk1 ih.2 δ)⟩
  | forgetReg _ ih =>
    exact ⟨.forgetReg ih.1, fun δ => .forgetReg (ih.2 δ)⟩
  | op v e _ ih =>
    exact ⟨.op v e ih.1, fun δ => .subEffectReg
      (.op v e (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | opFresh v e hf _ ih =>
    exact ⟨.opFresh v e hf ih.1, fun δ => .subEffectReg
      (.opFresh v e hf (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | inhale _ ih =>
    exact ⟨.inhale ih.1, fun δ => .subEffectReg
      (.inhale (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | inhaleTotal hav _ ih =>
    exact ⟨.inhaleTotal hav ih.1, fun δ => .subEffectReg
      (.inhaleTotal hav (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | exhale e hd _ ih =>
    exact ⟨.exhale e hd ih.1, fun δ => .subEffectReg
      (.exhale e hd (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | observe e hf _ ih =>
    exact ⟨.observe e hf ih.1, fun δ => .subEffectReg
      (.observe e hf (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | new _ ih =>
    exact ⟨.new ih.1, fun δ => .subEffectReg
      (.new (wk1 ih.2 δ)) (f.seq_assoc _ _ _ _)⟩
  | par h₁ h₂ ht ht' _ ih =>
    refine ⟨.par h₁ h₂ ht ht' ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg (.subEffectReg (.par h₁ h₂ ht ht' h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | refillTotal e hd ha _ ih =>
    refine ⟨.refillTotal e hd ha ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg (.subEffectReg (.refillTotal e hd ha h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | newInhaleTotal ha _ ih =>
    refine ⟨.newInhaleTotal ha ih.1, fun δ => ?_⟩
    have h := ih.2 (𝓔.wk (𝓔.wk δ))
    rw [f.fx_wk_eq, f.fx_wk_eq, ← LTyR.seq_wk, ← LTyR.seq_wk, f.wk_seq, f.wk_seq] at h
    exact .subEffectReg (.subEffectReg (.newInhaleTotal ha h)
      (f.seq_mono_right (f.seq_assoc _ _ _ _) _)) (f.seq_assoc _ _ _ _)
  | subEffectReg _ hle ih =>
    exact ⟨.subEffectReg ih.1 hle, fun δ =>
      .subEffectReg (ih.2 δ) (f.seq_mono_left hle δ)⟩
  | thenReg _ _ δ₀ ih =>
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyR.seq_seq, ← f.fx_seq_eq]
    exact .subEffectReg (ih.2 (𝓔.seq δ₀ δ)) (f.seq_assoc _ _ _ _)
  | @thenLab _ Γ _ _ _ _ _ _ _ φ ih =>
    obtain ⟨δ₀, rfl⟩ := rep Γ φ
    refine ⟨ih.2 δ₀, fun δ => ?_⟩
    rw [LTyR.seq_seq, LTyR.seq_seq, ← f.fx_seq_eq]
    exact ih.2 (𝓔.seq δ₀ δ)
  | eqEffectReg _ ihe _ ih ih' =>
    refine ⟨.eqEffectReg ih.1 ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectReg (ih.2 δ)
      (.effEq ihe (LTyR.set_seq _ _ _).symm) (ih'.2 δ)
  | eqEffectLab _ hM ihe _ ih ih' =>
    refine ⟨.eqEffectLab ih.1 hM ihe ih'.1, fun δ => ?_⟩
    exact .eqEffectLab (ih.2 δ) (by rw [LTyR.set_seq, LTyR.set_seq, hM])
      (.effEqLab ihe (LTyR.set_seq _ _ _).symm
        (LTyR.set_seq _ _ _).symm) (ih'.2 δ)

end SSA.BaseStructure.Proofs
