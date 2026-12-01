module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.AbortSequence.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.PureProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence CoreAxiom Derivation Equiv HasType Pure
  Refinement SequencingAxiom StructuralAxiom Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetIter.Semantics.Categorical

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]
set_option backward.isDefEq.respectTransparency false

section Erasure

variable {pe : ε}

/-- A pure unit-typed term is `()`. -/
theorem pure_unit {n : Nat} {β : BoundCtx (Ty α) n} {p : Tm Empty Φ n}
    (hp : Pure pe p) (ht : HasType Φ Γ₀ β p .unit) : Equiv pe Γ₀ β p .unit .unit :=
  (Equiv.unitEta ht).symm.trans (Equiv.letBeta hp ht (HasType.unit (β := β.snoc .unit)))

theorem split_argument {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} (f : Φ)
    (ht : HasType Φ Γ₀ β t (instrSrc (τ := Ty α) f)) :
    Equiv pe Γ₀ β (.op f t) (.let₁ t (.op f (.bv 0))) (instrTrg (τ := Ty α) f) := by
  have slot : HasType Φ Γ₀ (β.snoc (instrSrc f)) (.bv 0) (instrSrc f) :=
    HasType.bv (β := (β.snoc (instrSrc (τ := Ty α) f))) (ι := 0)
  have bt : HasType Φ Γ₀ (β.snoc (instrSrc f)) (.op f (.bv 0)) (instrTrg f) := .op slot
  have split := (Equiv.letEta (pureEff := pe) (HasType.op (f := f) ht)).symm.trans
    (Equiv.bindOp ht (HasType.bv (ι := 0)))
  exact split.trans (.let₁ (.refl ht) (Equiv.letEta bt))

private theorem erase_op_step (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n}
    (ih : Equiv pe Γ₀ β a (erase pe a) (instrSrc (τ := Ty α) f)) :
    Equiv pe Γ₀ β (.op f a) (erase pe (.op f a)) (instrTrg (τ := Ty α) f) := by
  classical
  by_cases hf : IsPure pe f
  · have hu : instrTrg (τ := Ty α) f = .unit := hpu f hf
    rw [show erase pe (.op f a) = .let₁ (erase pe a) .unit by simp [erase, hf]]
    have he := ih.hasType.2
    have call : HasType Φ Γ₀ (β.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0)) .unit :=
      hu ▸ HasType.op (f := f) HasType.bv
    have unitCall : Equiv pe Γ₀ (β.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0)) .unit
        (instrTrg (τ := Ty α) f) := by
      rw [hu]
      exact pure_unit (.op hf .bv) call
    exact (Equiv.op ih).trans ((split_argument f he).trans (.let₁ (.refl he) unitCall))
  · rw [show erase pe (.op f a) = .op f (erase pe a) by simp [erase, hf]]
    exact .op ih

/-- Erasure of declared-pure unit calls is a native equation. -/
theorem erase_equiv (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (h : HasType Φ Γ₀ β t A) :
    Equiv pe Γ₀ β t (erase pe t) A := by
  induction h with
  | fv _ => exact (‹Empty›).elim
  | bv => exact .refl .bv
  | unit => exact .refl .unit
  | op _ ih => exact erase_op_step hpu ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

theorem noPure_erase {n : Nat} (t : Tm Empty Φ n) : NoPure pe (erase pe t) := by
  classical
  induction t with
  | fv => trivial
  | bv => trivial
  | unit => trivial
  | op f a ih =>
    by_cases hf : IsPure pe f
    · rw [show erase pe (.op f a) = .let₁ (erase pe a) .unit by simp [erase, hf]]
      exact ⟨ih, trivial⟩
    · rw [show erase pe (.op f a) = .op f (erase pe a) by simp [erase, hf]]
      exact ⟨hf, ih⟩
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb => exact ⟨iha, ihb⟩
  | inl _ ih | inr _ ih | abort _ ih => exact ih
  | case _ _ _ ihe ihl ihr => exact ⟨ihe, ihl, ihr⟩

end Erasure

section Transport

open scoped LetSeq.StraightLine.Structural

variable {pe : ε}

private theorem pure_of_allTrue {n : Nat} {t : Tm Empty Φ n} (h : Pure (ε := Bool) false t) :
    Pure pe t := by
  induction h with
  | fv => exact .fv
  | bv => exact .bv
  | op hf _ _ => exact absurd hf (fun h => by cases h)
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

private theorem core_of_allTrue {n : Nat} {a b : Tm Empty Φ n}
    (h : CoreAxiom (ε := Bool) false a b) : CoreAxiom pe a b := by
  cases h with
  | structural h =>
    apply CoreAxiom.structural
    cases h with
    | letBeta hp => exact .letBeta (pure_of_allTrue hp)
    | letEta => exact .letEta _
    | unitEta => exact .unitEta _
    | pairBeta => exact .pairBeta _ _ _
    | pairEta => exact .pairEta _
    | caseBetaL => exact .caseBetaL _ _ _
    | caseBetaR => exact .caseBetaR _ _ _
    | caseEta => exact .caseEta _
    | emptyInitial => exact .emptyInitial _ _ _
  | sequencing h =>
    apply CoreAxiom.sequencing
    cases h with
    | bindOp => exact .bindOp _ _
    | bindLet => exact .bindLet _ _ _
    | bindLetPair => exact .bindLetPair _ _ _
    | bindLetCase => exact .bindLetCase _ _ _ _
    | bindPair => exact .bindPair _ _
    | bindCase => exact .bindCase _ _ _

private theorem equiv_of_allTrue {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : Equiv (ε := Bool) false Γ₀ β a b A) : Equiv pe Γ₀ β a b A := by
  induction h with
  | refl h => exact .refl h
  | symm _ ih => exact .symm ih
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih
  | ax law ha hb => exact .ax (core_of_allTrue law) ha hb

/-- Equations of the all-effectful signature hold at any purity test. -/
theorem abortEquiv_of_allTrue {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α}
    (h : AbortEquiv (ε := Bool) false Γ₀ β a b A) : AbortEquiv pe Γ₀ β a b A := by
  induction h with
  | equiv h => exact .equiv (equiv_of_allTrue h)
  | primitive law ha hb => exact .primitive law ha hb
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

end Transport

section Model

variable {pe : ε}

private theorem pureModel_eval {f : Φ} (hf : ¬ IsPure pe f)
    (x : Val α (instrSrc (τ := Ty α) f)) :
    (pureModel (Φ := Φ) pe).eval f x = (pendingModel (Φ := Φ)).eval f x := by
  classical
  simp only [pureModel, hf, false_and, dite_false]

/-- Without declared-pure calls, `pureModel` and the pending-request model agree. -/
theorem prunP_eq_prun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) : NoPure pe t → ∀ ρ : BoundEnv (Val α) β, prunP pe d ρ = prun d ρ := by
  induction d with
  | fv => intro _ _; rfl
  | bv => intro _ _; rfl
  | unit => intro _ _; rfl
  | op _ ih =>
    intro hn ρ
    unfold prunP prun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn.2 ρ]
    congr 1
    funext x
    exact pureModel_eval hn.1 x
  | let₁ _ _ iha ihb =>
    intro hn ρ
    unfold prunP prun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | pair _ _ iha ihb =>
    intro hn ρ
    unfold prunP prun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ, ihb hn.2 ρ]
  | let₂ _ _ iha ihb =>
    intro hn ρ
    unfold prunP prun at iha ihb ⊢
    simp only [LocallyNameless.Derivation.denote, iha hn.1 ρ]
    congr 1
    funext x
    exact ihb hn.2 _
  | inl _ ih | inr _ ih | abort _ ih =>
    intro hn ρ
    unfold prunP prun at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hn ρ]
  | case _ _ _ ihe ihl ihr =>
    intro hn ρ
    unfold prunP prun at ihe ihl ihr ⊢
    simp only [LocallyNameless.Derivation.denote, ihe hn.1 ρ]
    congr 1
    funext v
    split
    · exact ihl hn.2.1 _
    · exact ihr hn.2.2 _

private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (Val α) (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

private theorem pureArrow_apply {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : boundObj (ofTypeModel (Val α)) β) :
    (denoteOfType (Val α) (pureModel (Φ := Φ) pe) (Morphism.CaseIter.derivation d)).of
      (PUnit.unit, ρ) = prunP pe d (boundEnv (Val α) ρ) := by
  simp only [denoteOfType_eq, Morphism.CaseIter.denote_derivation, prunP]
  congr 1
  funext x
  exact x.elim

/-- With declared-pure primitives returning unit, `pureModel` belongs to the
repaired class at purity test `pe`. -/
theorem prunP_of_validAt (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A}
    (h : ValidAt pe d e) (ρ : BoundEnv (Val α) β) : prunP pe d ρ = prunP pe e ρ := by
  classical
  let := ofInstructionModel (Val α) (pureModel (Φ := Φ) pe)
  have arrows : denoteOfType (Val α) (pureModel (Φ := Φ) pe) (Morphism.CaseIter.derivation d) =
      denoteOfType (Val α) (pureModel (Φ := Φ) pe) (Morphism.CaseIter.derivation e) :=
    h (Kleisli.Adjunction.toKleisli (ofTypeMonad (Obs α Φ))) (ofTypeModel (Val α))
      (typingCoherent_ofType (ν := Empty) (fun _ : α => Nat) (pureModel (Φ := Φ) pe))
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun f hf => by
        refine ⟨TypeCat.ofHom (fun _ => cast (congrArg (Val α) (hpu f hf).symm) PUnit.unit), ?_⟩
        apply Kleisli.hom_ext
        apply ConcreteCategory.coe_ext
        funext x
        change (pureModel (Φ := Φ) pe).eval f x = pure _
        simp only [pureModel, hf, hpu f hf, and_self, dite_true]
        rfl)
  obtain ⟨packed, rfl⟩ := boundEnv_surjective β ρ
  rw [← pureArrow_apply, ← pureArrow_apply, arrows]

end Model

section Main

open scoped LetSeq.StraightLine.Structural

variable {pe : ε}

private theorem hasType_erase_op (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n}
    (ih : HasType Φ Γ₀ β (erase pe a) (instrSrc (τ := Ty α) f)) :
    HasType Φ Γ₀ β (erase pe (.op f a)) (instrTrg (τ := Ty α) f) := by
  classical
  by_cases hf : IsPure pe f
  · rw [show erase pe (.op f a) = .let₁ (erase pe a) .unit by simp [erase, hf], hpu f hf]
    exact .let₁ ih .unit
  · rw [show erase pe (.op f a) = .op f (erase pe a) by simp [erase, hf]]
    exact .op ih

private theorem hasType_erase (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α} (h : HasType Φ Γ₀ β t A) :
    HasType Φ Γ₀ β (erase pe t) A := by
  classical
  induction h with
  | fv => exact (‹Empty›).elim
  | bv => exact .bv
  | op _ ih => exact hasType_erase_op hpu ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

/-- Repaired equations are sound in the purity-indexed repaired class. -/
theorem validAt_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : AbortEquiv pe Γ₀ β t u A) : ValidAt pe d e :=
  (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe _ _).mp
    h.toLetIter

private theorem validAt_trans {n : Nat} {β : BoundCtx (Ty α) n} {t u w : Tm Empty Φ n} {A : Ty α}
    {d : Derivation Φ Γ₀ β t A} {e : Derivation Φ Γ₀ β u A} {g : Derivation Φ Γ₀ β w A}
    (h₁ : ValidAt pe d e) (h₂ : ValidAt pe e g) : ValidAt pe d g :=
  (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
    (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation g)).mp
    (((LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)).mpr h₁).trans
      ((LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
        (Morphism.CaseIter.derivation e) (Morphism.CaseIter.derivation g)).mpr h₂))

/-- Completeness with declared-pure unit-result primitives. -/
theorem abortEquiv_of_validAt (hpu : PureUnit (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (e : Derivation Φ Γ₀ β u A)
    (h : ValidAt pe d e) : AbortEquiv pe Γ₀ β t u A := by
  obtain ⟨d'⟩ := Derivation.ofHasType (hasType_erase hpu d.toHasType)
  obtain ⟨e'⟩ := Derivation.ofHasType (hasType_erase hpu e.toHasType)
  have ht : AbortEquiv pe Γ₀ β t (erase pe t) A := .equiv (erase_equiv hpu d.toHasType)
  have hu : AbortEquiv pe Γ₀ β u (erase pe u) A := .equiv (erase_equiv hpu e.toHasType)
  have valid : ValidAt pe d' e' :=
    validAt_trans (validAt_trans (validAt_of_abortEquiv d' d ht.symm) h)
      (validAt_of_abortEquiv e e' hu)
  have runs : ∀ ρ, prun d' ρ = prun e' ρ := fun ρ => by
    rw [← prunP_eq_prun d' (noPure_erase t) ρ, ← prunP_eq_prun e' (noPure_erase u) ρ]
    exact prunP_of_validAt hpu valid ρ
  exact (ht.trans (abortEquiv_of_allTrue ((abortEquiv_iff_prun_general d' e').mpr runs))).trans
    hu.symm

end Main

section Collapse

variable {pe : ε}

private theorem instantiate_lift {n : Nat} (t a : Tm Empty Φ n) :
    Tm.instantiate (Tm.lift t) a = t := by
  rw [Tm.instantiate, Tm.lift, Tm.bsubst_rename]
  calc
    Tm.bsubst (fun i => Fin.cases a (fun i => .bv i) i.succ) t =
        Tm.bsubst (fun i => .bv i) t := Tm.bsubst_congr (fun _ => rfl) t
    _ = Tm.rename (fun i => i) t := Tm.bsubst_bv_eq_rename _ _
    _ = t := Tm.rename_id _

/-- A declared-pure call from unit to empty makes every typed pair natively
equal: no deterministic set model can interpret it, and none is needed. -/
theorem equiv_of_pure_unit_empty {f : Φ} (hf : IsPure pe f)
    (hsrc : instrSrc (τ := Ty α) f = .unit) (htrg : instrTrg (τ := Ty α) f = .empty)
    {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (ht : HasType Φ Γ₀ β t A) (hu : HasType Φ Γ₀ β u A) : Equiv pe Γ₀ β t u A := by
  have call : HasType Φ Γ₀ β (.op f .unit) Silmaril.empty := by
    have h : HasType Φ Γ₀ β (.op f .unit) (instrTrg (τ := Ty α) f) :=
      .op (hsrc ▸ (HasType.unit : HasType Φ Γ₀ β .unit Silmaril.unit))
    rw [htrg] at h
    exact h
  have stuck : HasType Φ Γ₀ β (.abort (.op f .unit)) (Silmaril.empty : Ty α) := .abort call
  have callPure : LocallyNameless.Pure pe (Tm.abort (Tm.op f Tm.unit) : Tm Empty Φ n) :=
    .abort (.op hf .unit)
  have beta : ∀ {w : Tm Empty Φ n}, HasType Φ Γ₀ β w A →
      Equiv pe Γ₀ β (.let₁ (.abort (.op f .unit)) (Tm.lift w)) w A := fun hw => by
    have h := Equiv.letBeta callPure stuck (HasType.lift (B := (Silmaril.empty : Ty α)) hw)
    rwa [instantiate_lift] at h
  exact (beta ht).symm.trans ((Equiv.emptyInitial call (HasType.lift (B := (Silmaril.empty : Ty α)) ht)
    (HasType.lift (B := (Silmaril.empty : Ty α)) hu)).trans
    (beta hu))

end Collapse

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Pure.PureProofs
