module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open

/-! # Effectful completeness at every bound context

`eff_iff` (atomic contexts) is lifted to every bound context by induction on
the number of compound slots (`nonAtoms`), as in `MixedProofs` and
`ShapeTreeProofs.reflect`: a compound slot is exchanged to the newest
position and opened at each of its shapes (`MixedProofs.shape_ext_at`; a slot
of a type without shapes yields no obligation).

- `CtorPure` is stable under renaming and under substitution of pure terms,
  so every opened term keeps its witness (`ctorPure_open`), and its typing is
  `Shape.open_typed`.
- Runs transport along the opening at the run level: the opened term's run
  at a separated environment is the original's run at the pulled-back
  environment extended by the shape's symbol value (`mrun_open_pull`,
  `mrun_rename_pull`), and the pulled-back environment stays separated.
  Validity enters only through `mrun_of_validAt` at the original context.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs

open LocallyNameless (AbortEquiv Derivation HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

set_option backward.isDefEq.respectTransparency false

section Stable

omit [HasTy Φ (Ty α)] in
theorem ctorPure_of_pure {n : Nat} {t : Tm Empty Φ n} (h : Pure pe t) : CtorPure pe t := by
  induction h with
  | fv => trivial
  | bv => trivial
  | unit => trivial
  | op _ _ ih => exact ih
  | let₁ _ _ iha ihb => exact ⟨iha, ihb⟩
  | let₂ _ _ iha ihb => exact ⟨iha, ihb⟩
  | case _ _ _ ihe ihl ihr => exact ⟨ihe, ihl, ihr⟩
  | pair ha hb => exact ⟨ha, hb⟩
  | inl ha => exact ha
  | inr hb => exact hb
  | abort ha => exact ha

omit [HasTy Φ (Ty α)] in
theorem CtorPure.rename : {n m : Nat} → {t : Tm Empty Φ n} → CtorPure pe t → (ρ : Fin n → Fin m) →
    CtorPure pe (t.rename ρ)
  | _, _, .fv _, _, _ => trivial
  | _, _, .bv _, _, _ => trivial
  | _, _, .unit, _, _ => trivial
  | _, _, .op _ a, h, ρ => CtorPure.rename (t := a) h ρ
  | _, _, .let₁ _ _, h, ρ => ⟨CtorPure.rename h.1 ρ, CtorPure.rename h.2 _⟩
  | _, _, .let₂ _ _, h, ρ => ⟨CtorPure.rename h.1 ρ, CtorPure.rename h.2 _⟩
  | _, _, .case _ _ _, h, ρ => ⟨CtorPure.rename h.1 ρ, CtorPure.rename h.2.1 _, CtorPure.rename h.2.2 _⟩
  | _, _, .pair _ _, h, ρ => ⟨h.1.rename ρ, h.2.rename ρ⟩
  | _, _, .inl _, h, ρ => (show Pure pe _ from h).rename ρ
  | _, _, .inr _, h, ρ => (show Pure pe _ from h).rename ρ
  | _, _, .abort _, h, ρ => (show Pure pe _ from h).rename ρ

omit [HasTy Φ (Ty α)] in
theorem CtorPure.bsubst : {n m : Nat} → {t : Tm Empty Φ n} → CtorPure pe t →
    {σ : Fin n → Tm Empty Φ m} → (∀ i, Pure pe (σ i)) → CtorPure pe (t.bsubst σ)
  | _, _, .fv _, _, _, _ => trivial
  | _, _, .bv i, _, _, hσ => ctorPure_of_pure (hσ i)
  | _, _, .unit, _, _, _ => trivial
  | _, _, .op _ a, h, _, hσ => CtorPure.bsubst (t := a) h hσ
  | _, _, .let₁ _ _, h, _, hσ => ⟨CtorPure.bsubst h.1 hσ, CtorPure.bsubst h.2 (Pure.upSub hσ)⟩
  | _, _, .let₂ _ _, h, _, hσ =>
    ⟨CtorPure.bsubst h.1 hσ, CtorPure.bsubst h.2 (Pure.upSub (Pure.upSub hσ))⟩
  | _, _, .case _ _ _, h, _, hσ =>
    ⟨CtorPure.bsubst h.1 hσ, CtorPure.bsubst h.2.1 (Pure.upSub hσ), CtorPure.bsubst h.2.2 (Pure.upSub hσ)⟩
  | _, _, .pair _ _, h, _, hσ => ⟨h.1.bsubst hσ, h.2.bsubst hσ⟩
  | _, _, .inl _, h, _, hσ => (show Pure pe _ from h).bsubst hσ
  | _, _, .inr _, h, _, hσ => (show Pure pe _ from h).bsubst hσ
  | _, _, .abort _, h, _, hσ => (show Pure pe _ from h).bsubst hσ

/-- Opening a slot at a shape keeps constructor arguments pure: the slot is
replaced by the shape's symbolic value, which is pure. -/
theorem ctorPure_open {R : Ty α} (s : Shape R) {n : Nat} (Δ : BoundCtx (Ty α) n)
    {t : Tm Empty Φ (n + 1)} (h : CtorPure pe t) : CtorPure pe (s.open Δ t) := by
  refine CtorPure.bsubst h (fun i => Fin.cases ?_ (fun _ => .bv) i)
  have := PureAtomProofs.free_pure (Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ))
  rwa [MixedProofs.ofSymbol_term] at this

end Stable

section Roots

/-- At an atomic context, equal runs at separated environments reflect. -/
theorem eff_reflect_atomic (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe)
    {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) {C : Ty α} {t u : Tm Empty Φ n}
    (d₁ : Derivation Φ Γ₀ Γ t C) (d₂ : Derivation Φ Γ₀ Γ u C) (ht : CtorPure pe t) (hu : CtorPure pe u)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) :
    AbortEquiv pe Γ₀ Γ t u C := by
  obtain ⟨T, F, Et, oT, rT⟩ := eexpr_compiles hT hΓ (EExpr.of_typed d₁.toHasType ht)
  obtain ⟨U, G, Eu, oU, rU⟩ := eexpr_compiles hT hΓ (EExpr.of_typed d₂.toHasType hu)
  have core := DispTreeProofs.main hps _ ShapeTreeProofs.SCtx.root T F U G rfl oT oU rT rU trivial trivial
    (DispTreeProofs.der T F) (DispTreeProofs.der U G) (fun ch htot ρ sep _ _ =>
      (ReplyQueryProofs.choiceRuns_of_abortEquiv (DispTreeProofs.der T F) d₁ Et.symm ch htot ρ sep).trans
        ((H ch htot ρ sep).trans
          (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ (DispTreeProofs.der U G) Eu ch htot ρ sep)))
  exact Et.trans (core.trans Eu.symm)

/-- **Reflection by compound-slot count.** -/
theorem eff_reflect_count (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe) :
    ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {C : Ty α} {t u : Tm Empty Φ n} (d₁ : Derivation Φ Γ₀ Γ t C) (d₂ : Derivation Φ Γ₀ Γ u C),
      CtorPure pe t → CtorPure pe u →
      (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
        mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) →
      AbortEquiv pe Γ₀ Γ t u C := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc C t u d₁ d₂ ht hu H
    by_cases zero : c = 0
    · exact eff_reflect_atomic hps hT (atomic_of_nonAtoms (hc.trans zero)) d₁ d₂ ht hu H
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply ShapeTreeProofs.unexchange k
        have dt := d₁.rename (exchange _ k)
        have du := d₂.rename (exchange _ k)
        refine MixedProofs.shape_ext_at _ dt.toHasType du.toHasType (fun s => ?_)
        let dot : Derivation Φ Γ₀ _ (s.open (removeSlot _ k) (t.rename (exchangeFun _ k))) C :=
          Classical.choice (Derivation.ofHasType (s.open_typed dt.toHasType))
        let dou : Derivation Φ Γ₀ _ (s.open (removeSlot _ k) (u.rename (exchangeFun _ k))) C :=
          Classical.choice (Derivation.ofHasType (s.open_typed du.toHasType))
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dot dou
          (ctorPure_open s _ (CtorPure.rename ht _)) (ctorPure_open s _ (CtorPure.rename hu _)) (fun ch htot ρ sep => ?_)
        · rw [nonAtoms_extend]
          omega
        · rw [ShapeReplyProofs.mrun_open_pull htot s (d₁.rename (exchange _ k)) dot ρ sep,
            ShapeReplyProofs.mrun_open_pull htot s (d₂.rename (exchange _ k)) dou ρ sep,
            ShapeTreeProofs.mrun_rename_pull, ShapeTreeProofs.mrun_rename_pull]
          exact H ch htot _ (MixedProofs.separated_pull _ (MixedProofs.exchange_injective _ k)
            (MixedProofs.separated_snoc hk
              (MixedProofs.separated_pull _ (MixedProofs.weaken_injective s _) sep) _))

/-- **Completeness from ordinary typings with requests, at every bound
context.** Compound slots (products, sums, `empty`) are opened at their
shapes; constructor arguments stay pure (`CtorPure`). -/
theorem eff_iff_ctx (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe)
    {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α} {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) (ht : CtorPure pe t) (hu : CtorPure pe u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun hv => eff_reflect_count hps hT _ rfl e₁ e₂ ht hu
    (fun _ htot ρ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) hv ρ)⟩

end Roots

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs
