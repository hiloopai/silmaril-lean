module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Bind
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Defs

/-! # Completeness with compound input slots

`reflect` proves, by induction on an `OpenPair` witness, that equal runs in
every admissible choice model at every separated environment give repaired
equality. No validity is transported between contexts; only runs are.
- At a `base` witness both terms compile to shape trees (`compile`), which
  `ShapeTreeProofs.main` compares under the root closure.
- At a `slot k` witness the slot is exchanged to the newest position
  (`exchange`), and the opened terms are compared at every shape. Their runs
  at a separated environment of the shape's context are the original runs at
  the environment read back through the shape and the exchange
  (`mrun_open_pull`, `mrun_rename`): the compound slot holds the shape's
  value built from the fresh atoms, so it needs no codes of its own, and the
  read-back environment is separated (`separated_snoc`, `separated_pull`).
  Shape extensionality (`shape_ext_at`) reassembles, and the inverse exchange
  (`exchangeInv`) puts the slot back.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

omit [HasEff Φ ε] in
/-- Running along a renaming reads the environment back. -/
theorem mrun_rename_pull {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)}
    {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m} {t : Tm Empty Φ n} {A : Ty α}
    (dd : Derivation Φ Γ₀ β t A) (W : BoundCtx.Renaming β δ) (ρ : BoundEnv (CVal α Φ) δ) :
    mrun M (dd.rename W) ρ = mrun M dd (cpullEnv W ρ) :=
  ShapeReplyProofs.mrun_rename dd W _ ρ (fun _ => (cast_heq _ _).symm)

/-- Repaired equality is reflected along the exchange of a slot. -/
theorem unexchange {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Φ (n + 1)}
    (h : AbortEquiv pe Γ₀ ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) C) :
    AbortEquiv pe Γ₀ Γ t u C := by
  have back := MixedProofs.abortEquiv_rename_at h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

/-- **Reflection with opened slots.** -/
theorem reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    {C : Ty α} → {t u : Tm Empty Φ n} → OpenPair pe Γ C t u →
      ∀ (d₁ : Derivation Φ Γ₀ Γ t C) (d₂ : Derivation Φ Γ₀ Γ u C),
        (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
          mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) →
        AbortEquiv pe Γ₀ Γ t u C := by
  intro n Γ C t u h
  induction h with
  | base ht hu =>
    intro d₁ d₂ H
    obtain ⟨T, F, Et, oT, rT⟩ := compile ht
    obtain ⟨U, G, Eu, oU, rU⟩ := compile hu
    have core := main hps _ (PCtx.root (Δ := _) (C := _)) T F U G rfl oT oU rT rU trivial trivial
      (der T F) (der U G) (fun ch htot ρ sep _ =>
        (ReplyQueryProofs.choiceRuns_of_abortEquiv (der T F) d₁ Et.symm ch htot ρ sep).trans
          ((H ch htot ρ sep).trans
            (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ (der U G) Eu ch htot ρ sep)))
    exact Et.trans (core.trans Eu.symm)
  | @slot n Γ C t u k hk ht hu _ ih =>
    intro d₁ d₂ H
    apply unexchange k
    have dt := d₁.rename (exchange Γ k)
    have du := d₂.rename (exchange Γ k)
    refine MixedProofs.shape_ext_at _ dt.toHasType du.toHasType (fun s => ?_)
    let dot : Derivation Φ Γ₀ _ (s.open (removeSlot Γ k) (t.rename (exchangeFun Γ k))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed dt.toHasType))
    let dou : Derivation Φ Γ₀ _ (s.open (removeSlot Γ k) (u.rename (exchangeFun Γ k))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed du.toHasType))
    refine ih s dot dou (fun ch htot ρ sep => ?_)
    rw [ShapeReplyProofs.mrun_open_pull htot s (d₁.rename (exchange Γ k)) dot ρ sep,
      ShapeReplyProofs.mrun_open_pull htot s (d₂.rename (exchange Γ k)) dou ρ sep,
      mrun_rename_pull, mrun_rename_pull]
    exact H ch htot _ (MixedProofs.separated_pull _ (MixedProofs.exchange_injective _ k)
      (MixedProofs.separated_snoc hk
        (MixedProofs.separated_pull _ (MixedProofs.weaken_injective s _) sep) _))

/-- **Completeness with compound input slots.** -/
theorem pair_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (h : OpenPair pe Δ C t u) (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ :=
  ⟨fun hab => validAt_of_abortEquiv _ _ hab, fun hv => reflect hps h e₁ e₂ (fun _ htot ρ _ =>
    SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) hv ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs
