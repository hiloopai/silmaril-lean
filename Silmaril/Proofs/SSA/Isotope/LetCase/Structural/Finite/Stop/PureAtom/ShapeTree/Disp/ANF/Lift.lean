module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Roots

/-! # Sequencing constructor arguments

Constructor arguments are sequenced out by laws that are already available:
- `pair_seq`: `(a, b) ≡ let x = a in let y = b in (x, y)`, natively, by
  `pairEta` read backwards at `(a, b)` and then `pairBeta` (which has no
  purity premise);
- `inl_seq`, `inr_seq`: `inl a ≡ let x = a in inl x`, natively, by `caseEta`
  read backwards at `inl a` and then `caseBetaL` (`caseBetaR`);
- `abort_seq`: `abort a ≡ let x = a in abort x` is the `AbortSequence`
  rule of the repaired relation (`AbortEquiv`).

`ctorLift_equiv`: every typed term is repaired-equivalent to its `ctorLift`,
whose constructor arguments are variables (`ctorPure_ctorLift`). Hence
`typed_iff`: completeness from ordinary typings for any two typed terms, at
every bound context.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs

open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

section Seq

variable {n : Nat} {Γ : BoundCtx (Ty α) n}

/-- A pair sequences its components left to right. -/
theorem pair_seq {A B : Ty α} {a b : Tm Empty Φ n} (ha : HasType Φ Γ₀ Γ a A) (hb : HasType Φ Γ₀ Γ b B) :
    Equiv pe Γ₀ Γ (.pair a b) (.let₁ a (.let₁ b.lift (.pair (.bv 1) (.bv 0)))) (.product A B) :=
  (Equiv.pairEta (.pair ha hb)).symm.trans (Equiv.pairBeta ha hb (.pair .bv .bv))

/-- A left injection sequences its argument. -/
theorem inl_seq {A B : Ty α} {a : Tm Empty Φ n} (ha : HasType Φ Γ₀ Γ a A) :
    Equiv pe Γ₀ Γ (.inl a) (.let₁ a (.inl (.bv 0))) (.coprod A B) :=
  (Equiv.caseEta (.inl ha)).symm.trans (Equiv.caseBetaL ha (.inl .bv) (.inr (.bv : HasType Φ Γ₀ (Γ.snoc B) (.bv 0) B)))

/-- A right injection sequences its argument. -/
theorem inr_seq {A B : Ty α} {b : Tm Empty Φ n} (hb : HasType Φ Γ₀ Γ b B) :
    Equiv pe Γ₀ Γ (.inr b) (.let₁ b (.inr (.bv 0))) (.coprod A B) :=
  (Equiv.caseEta (.inr hb)).symm.trans (Equiv.caseBetaR hb (.inl (.bv : HasType Φ Γ₀ (Γ.snoc A) (.bv 0) A)) (.inr .bv))

/-- `abort` sequences its argument (the repaired empty-sequencing rule). -/
theorem abort_seq {C : Ty α} {a : Tm Empty Φ n} (ha : HasType Φ Γ₀ Γ a .empty) :
    AbortEquiv pe Γ₀ Γ (.abort a) (.let₁ a (.abort (.bv 0))) C :=
  .primitive (.sequence ha) (.abort ha) (.let₁ ha (.abort .bv))

end Seq

omit [HasTy Φ (Ty α)] in
theorem ctorPure_ctorLift : {n : Nat} → (t : Tm Empty Φ n) → CtorPure pe (ctorLift t)
  | _, .fv _ => trivial
  | _, .bv _ => trivial
  | _, .unit => trivial
  | _, .op _ a => ctorPure_ctorLift (n := _) a
  | _, .let₁ a b => ⟨ctorPure_ctorLift a, ctorPure_ctorLift b⟩
  | _, .let₂ a c => ⟨ctorPure_ctorLift a, ctorPure_ctorLift c⟩
  | _, .case e l r => ⟨ctorPure_ctorLift e, ctorPure_ctorLift l, ctorPure_ctorLift r⟩
  | _, .pair a b => ⟨ctorPure_ctorLift a, CtorPure.rename (ctorPure_ctorLift b) _, .bv, .bv⟩
  | _, .inl a => ⟨ctorPure_ctorLift a, .bv⟩
  | _, .inr b => ⟨ctorPure_ctorLift b, .bv⟩
  | _, .abort a => ⟨ctorPure_ctorLift a, .bv⟩

/-- **Every typed term is repaired-equivalent to its constructor lifting.** -/
theorem ctorLift_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (h : HasType Φ Γ₀ Γ t A) : AbortEquiv pe Γ₀ Γ t (ctorLift t) A := by
  induction h with
  | fv h => nomatch h
  | bv => exact .equiv (.refl .bv)
  | unit => exact .equiv (.refl .unit)
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | pair _ _ iha ihb =>
    exact (Refinement.pair iha ihb).trans (.equiv (pair_seq iha.hasType.2 ihb.hasType.2))
  | inl _ ih => exact (Refinement.inl ih).trans (.equiv (inl_seq ih.hasType.2))
  | inr _ ih => exact (Refinement.inr ih).trans (.equiv (inr_seq ih.hasType.2))
  | abort _ ih => exact (Refinement.abort ih).trans (abort_seq ih.hasType.2)

/-- **Completeness from ordinary typings**, for any two typed terms at any
bound context. -/
theorem typed_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α} {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have Lt := ctorLift_equiv (pe := pe) e₁.toHasType
  have Lu := ctorLift_equiv (pe := pe) e₂.toHasType
  obtain ⟨d₁⟩ := Derivation.ofHasType Lt.hasType.2
  obtain ⟨d₂⟩ := Derivation.ofHasType Lu.hasType.2
  have valid : ValidAt pe d₁ d₂ :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv d₁ e₁ (AbortEquiv.symm Lt)) h)
      (validAt_of_abortEquiv e₂ d₂ Lu)
  exact Lt.trans (((eff_iff_ctx hpi d₁ d₂ (ctorPure_ctorLift t) (ctorPure_ctorLift u)).mpr valid).trans
    (AbortEquiv.symm Lu))

/-- **Reflection of equal runs**, for any two typed terms at any bound
context: equal runs in every admissible choice model at every separated
environment give repaired equivalence. -/
theorem abortEquiv_of_choiceRuns (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α} {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) (H : ChoiceRuns pe e₁ e₂) :
    AbortEquiv pe Γ₀ Δ t u C := by
  have Lt := ctorLift_equiv (pe := pe) e₁.toHasType
  have Lu := ctorLift_equiv (pe := pe) e₂.toHasType
  obtain ⟨d₁⟩ := Derivation.ofHasType Lt.hasType.2
  obtain ⟨d₂⟩ := Derivation.ofHasType Lu.hasType.2
  have core := eff_reflect_count hpi _ rfl d₁ d₂ (ctorPure_ctorLift t) (ctorPure_ctorLift u)
    (fun ch htot ρ sep =>
      (ReplyQueryProofs.choiceRuns_of_abortEquiv d₁ e₁ (AbortEquiv.symm Lt) ch htot ρ sep).trans
        ((H ch htot ρ sep).trans (ReplyQueryProofs.choiceRuns_of_abortEquiv e₂ d₂ Lu ch htot ρ sep)))
  exact Lt.trans (core.trans (AbortEquiv.symm Lu))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs
