module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Pure facts at a fork

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
Adapts the ceiling and fork rules of `Ref/Assn` and `Conc/MetaDerived`
at `711cf0c`. See also `Conc/MetaSimAt` at `c046b5a`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {share eqfx : Bool} {μ : Mode} {U V : CAssn T Γ} {r : CTm T Γ l .reg} {ε δ : 𝓔.E Γ}

/-- Apply any inherited rule to revised premises. -/
theorem inherit_step {c : CRule} {j : CJudg T 𝓔}
    (st : CStep Sg 𝓔 Ax (Updated Sg 𝓔 Ax share eqfx) c j) (hc : inherited eqfx c) :
    Updated Sg 𝓔 Ax share eqfx j :=
  .step hc st (fun _ h => h)

theorem consequence (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : V.Entails U) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r V ε) :=
  inherit_step (.conseq _ h hu) rfl

theorem sub_effect (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : 𝓔.le U ε δ) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r U δ) :=
  inherit_step (.subEffectReg _ h hu) rfl

theorem ceil_pure (U : CAssn T Γ) : (ceil U).IsPure :=
  fun _ _ _ h => h

theorem ceil_universal (hp : V.IsPure) : (ceil U).Entails V ↔ U.Entails V :=
  ⟨fun h γ w hw => h γ ⟨w, hw⟩, fun h γ w ⟨z, hz⟩ => hp γ z w (h γ hz)⟩

theorem ceil_subst (U : CAssn T Γ) (σ : Subst Γ Δ) : (ceil U).substS σ = ceil (U.substS σ) :=
  rfl

variable {B Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx} {b : Bool}
  {c c' : CTm T Γ (.arr .unit) .reg} {p p' : CTm T (.base T.tid :: Γ) l .reg} {εc : 𝓔.E Γ}

theorem child_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ) :
    (child true B Q F).Entails ((child false B Q F).and Φ) :=
  fun γ _ hw => ⟨hw.1, (ceil_universal hp).2 he γ hw.2⟩

/-- Krishnaswami's fork rule with a chosen pure consequence. -/
theorem fork_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .part L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .fork hB (consequence hc (child_pure hp he)) hr

/-- Krishnaswami's total rule retains the no-held check and the exact exit lockset. -/
theorem forkTotal_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hH : ∀ γ, ((B.assn.star F).sat γ).Nonempty → ∀ w ∈ T.sem (B.at γ), NoHeld w)
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .tot (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .tot L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .tot L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  .forkTotal hB hH (consequence hc (child_pure hp he)) hr

theorem cong_fork (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.eqReg b L.wk p p' ((handle (.var .z) Q.wk).star F.wk))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p') (B.assn.star F)) :=
  .congFork hB (inherit_step (.eqConseq hc (child_pure hp he)) rfl) hr

/-- A context with its hole in the child. The parent is unchanged. -/
theorem child_hole (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p) (B.assn.star F)) :=
  cong_fork hp he hB hc (inherit_step (.reflReg hr) rfl)

/-- Adding the pure fact to the child premise preserves every derivation. -/
theorem enable_sharing {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax false eqfx j) :
    Updated Sg 𝓔 Ax true eqfx j := by
  induction d
  case step hc st _ ih => exact inherit_step (st.mono ih) hc
  case fork hp _ _ hc hr => exact .fork hp (consequence hc (fun _ _ h => h.1)) hr
  case forkTotal hp hh _ _ hc hr => exact .forkTotal hp hh (consequence hc (fun _ _ h => h.1)) hr
  case congFork hp _ _ hc hr =>
    exact .congFork hp (inherit_step (.eqConseq hc (fun _ _ h => h.1)) rfl) hr
  all_goals rule_by_tag SSA.RefinedConcurrent.Updated <;> assumption

theorem enable_eq_effect {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax share false j) :
    Updated Sg 𝓔 Ax share true j := by
  induction d
  case step c _ _ hc st _ ih =>
    exact inherit_step (st.mono ih) (by cases c <;> first | rfl | exact hc)
  all_goals rule_by_tag SSA.RefinedConcurrent.Updated <;> assumption

/-- In the child's resource only the observation and the transfer are
    required. The parent resource is existentially quantified separately. -/
theorem child_at (γ : I.env Γ) (z : LPart 𝔸 W T.Fml) :
    z ∈ (child true B Q F).sat γ ↔
      z ∈ ((Ref.obsA T Γ Q.lv ∅).star B.assn).sat γ ∧ ((B.assn.star F).sat γ).Nonempty :=
  Iff.rfl

theorem child_frame (G : CAssn T Γ) : (child true B Q (F.star G)).Entails (child true B Q F) := by
  intro γ z h
  refine ⟨h.1, ?_⟩
  have t : ((B.assn.star (F.star G)).sat γ).Nonempty := h.2
  rw [← Std.star_assoc] at t
  exact Assn.nonempty_of_star t

/-- Krishnaswami's local equality of assertions suffices for equality
    beside the same separating frame. -/
theorem star_congr (h : ∀ γ, (F.sat γ).Nonempty → U.sat γ = V.sat γ) : U.star F = V.star F := by
  apply Assn.ext
  intro γ
  ext z
  constructor
  · rintro ⟨x, y, p, q, j⟩
    exact ⟨x, y, h γ ⟨y, q⟩ ▸ p, q, j⟩
  · rintro ⟨x, y, p, q, j⟩
    exact ⟨x, y,(h γ ⟨y, q⟩).symm ▸ p, q, j⟩

end SSA.RefinedConcurrent.Proofs
