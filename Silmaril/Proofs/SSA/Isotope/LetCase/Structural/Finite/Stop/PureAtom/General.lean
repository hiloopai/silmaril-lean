module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Named
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Defs

/-! # Mixed reflection at every bound context

The non-atom slots are eliminated one at a time. Exchange a non-atom slot to the
newest position, split it by shape extensionality at the current purity test,
and read the code-model environment back across the renaming and the shape
opening. Each step lowers the number of non-atom slots; atomic contexts are the
base case.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs

open LocallyNameless (AbortEquiv Derivation Equiv Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open PureAtomProofs (free_pure)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- Read a target environment back along a renaming. -/
@[expose] def cpullEnv {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Φ) δ) : BoundEnv (CVal α Φ) β :=
  fun i => cast (congrArg (CVal α Φ) (ren.typed i)) (tgt (ren.toFun i))

theorem crun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Φ) δ) :
    crun pe (d.rename ren) tgt = crun pe d (cpullEnv ren tgt) :=
  crun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

/-- Running a shape's opening at any environment runs the body at the
environment read back through the shape, extended by the shape's value. -/
theorem crun_open_pull (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Φ (n + 1)} (dk : Derivation Φ Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Φ Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Φ) (s.extend Δ).2) :
    crun pe dopen ρ = crun pe dk (cpullEnv ((s.weaken Δ).up R)
      (ρ.snoc ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ)).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have spure : LocallyNameless.Pure pe ((s.symbol Δ).term : Tm Empty Φ _) := by
    have := free_pure (Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Δ))
    rwa [ofSymbol_term] at this
  have beta := Equiv.letBeta spure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [crun_of_abortEquiv hpa dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (crun pe (s.symbol Δ).derivation ρ >>= fun y =>
    crun pe (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [crun_symbol, pure_bind]
  exact crun_rename_pull dk _ _

/-- Repaired equality at purity test `pe` is reflected along the exchange of a
slot to the newest position. -/
private theorem unexchange {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} (k : Fin (n + 1))
    {t u : Tm Empty Φ (n + 1)} {A : Ty α}
    (h : AbortEquiv pe Γ₀ ((removeSlot Γ k).snoc (Γ.get k))
      (t.rename (exchange Γ k).toFun) (u.rename (exchange Γ k).toFun) A) :
    AbortEquiv pe Γ₀ Γ t u A := by
  have back := abortEquiv_rename_at h (exchangeInv Γ k)
  have id_t : (t.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = t := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) t).trans (Tm.rename_id t)
  have id_u : (u.rename (exchange Γ k).toFun).rename (exchangeInv Γ k).toFun = u := by
    rw [Tm.rename_comp]
    exact (Tm.rename_congr (fun i => exchange_back_to Γ k i) u).trans (Tm.rename_id u)
  rwa [id_t, id_u] at back

section Separated

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Reading back along an injective renaming keeps atom codes distinct. -/
theorem separated_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (hinj : Function.Injective ren.toFun)
    {tgt : BoundEnv (CVal α Φ) δ} (hsep : Separated tgt) : Separated (cpullEnv ren tgt) := by
  intro i j a b hi hj heq
  simp only [cpullEnv, cast_cast] at heq
  exact hinj (hsep _ _ a b ((ren.typed i).trans hi) ((ren.typed j).trans hj) heq)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem up_injective {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (hinj : Function.Injective ren.toFun) (R : Ty α) :
    Function.Injective (ren.up R).toFun := by
  intro x y h
  cases x using Fin.cases <;> cases y using Fin.cases
  · rfl
  · exact absurd h.symm (Fin.succ_ne_zero _)
  · exact absurd h (Fin.succ_ne_zero _)
  · exact congrArg Fin.succ (hinj (Fin.succ_injective _ h))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem weaken_injective {R : Ty α} (s : Shape R) {n : Nat} (Δ : BoundCtx (Ty α) n) :
    Function.Injective (s.weaken Δ).toFun := by
  induction s generalizing n with
  | atom => exact Fin.succ_injective _
  | unit => exact fun _ _ h => h
  | pair s₁ s₂ ih₁ ih₂ => exact (ih₁ _).comp (ih₂ Δ)
  | inl s ih => exact ih Δ
  | inr s ih => exact ih Δ

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem exchange_injective {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1)) :
    Function.Injective (exchange Γ k).toFun :=
  Function.LeftInverse.injective (exchange_back_to Γ k)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- A newest slot that is not an atom does not affect separation. -/
theorem separated_snoc {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α} (hR : isAtom R = false)
    {ρ : BoundEnv (CVal α Φ) Γ} (hsep : Separated ρ) (v : CVal α Φ R) :
    Separated (ρ.snoc v) := by
  intro i j a b hi hj heq
  cases i using Fin.cases with
  | zero =>
    have hR' : R = .base a := hi
    subst hR'
    simp [isAtom] at hR
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have hR' : R = .base b := hj
      subst hR'
      simp [isAtom] at hR
    | succ j => exact congrArg Fin.succ (hsep i j a b hi hj heq)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Canonical inputs are separated. -/
theorem codeEnv_separatedAll {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) :
    Separated (codeEnv (Φ := Φ) hΔ) := by
  intro i j a b hi hj heq
  simp only [codeEnv, cast_cast] at heq
  exact Fin.ext (Code.input.inj ((cast_eq _ _).symm.trans (heq.trans (cast_eq _ _))))

end Separated

section Inputs

/-- Every atom slot holds an input generator. -/
@[expose] def InputEnv {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) Γ) : Prop :=
  ∀ (i : Fin n) (a : α) (hi : Γ.get i = .base a), ∃ k : Nat,
    cast (congrArg (CVal α Φ) hi) (ρ i) = (Code.input k : Code Φ)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inputEnv_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) {tgt : BoundEnv (CVal α Φ) δ} (h : InputEnv tgt) :
    InputEnv (cpullEnv ren tgt) := by
  intro i a hi
  obtain ⟨k, hk⟩ := h (ren.toFun i) a ((ren.typed i).trans hi)
  refine ⟨k, ?_⟩
  simp only [cpullEnv, cast_cast]
  exact hk

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inputEnv_snoc {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α} (hR : isAtom R = false)
    {ρ : BoundEnv (CVal α Φ) Γ} (h : InputEnv ρ) (v : CVal α Φ R) : InputEnv (ρ.snoc v) := by
  intro i a hi
  cases i using Fin.cases with
  | zero =>
    have hR' : R = .base a := hi
    subst hR'
    simp [isAtom] at hR
  | succ i => exact h i a hi

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem codeEnv_inputs {n : Nat} {Δ : BoundCtx (Ty α) n} (hΔ : Atomic Δ) :
    InputEnv (codeEnv (Φ := Φ) hΔ) :=
  fun i _ hi => ⟨i.val, PureAtomProofs.codeEnv_var hΔ i hi⟩

end Inputs

private theorem reflect_count (hpa : PureProduct (α := α) (Φ := Φ) pe) :
    ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A),
      (∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → crun pe d ρ = crun pe e ρ) →
        AbortEquiv pe Γ₀ Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e eq
    by_cases zero : c = 0
    · have hΔ := atomic_of_nonAtoms (hc.trans zero)
      exact abortEquiv_of_crun hpa hΔ d e (eq _ (codeEnv_separatedAll hΔ))
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange k
        apply shape_ext_at _ (d.rename (exchange _ k)).toHasType (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ hρ
          rw [crun_open_pull hpa s _ dopen, crun_open_pull hpa s _ eopen, crun_rename_pull,
            crun_rename_pull]
          exact eq _ (separated_pull _ (exchange_injective _ k)
            (separated_pull _ (up_injective _ (weaken_injective s _) _)
              (separated_snoc hk hρ _)))

private theorem reflect_count_inputs (hpa : PureProduct (α := α) (Φ := Φ) pe) :
    ∀ (c : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = c →
    ∀ {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A),
      (∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → InputEnv ρ → crun pe d ρ = crun pe e ρ) →
        AbortEquiv pe Γ₀ Γ t u A := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro n Γ hc t u A d e eq
    by_cases zero : c = 0
    · have hΔ := atomic_of_nonAtoms (hc.trans zero)
      exact abortEquiv_of_crun hpa hΔ d e (eq _ (codeEnv_separatedAll hΔ) (codeEnv_inputs hΔ))
    · cases Γ with
      | nil => simp [nonAtoms] at hc; omega
      | @snoc m β B =>
        obtain ⟨k, hk⟩ := exists_nonAtom (β.snoc B) (by omega)
        have fewer := nonAtoms_removeSlot (β.snoc B) k hk
        apply unexchange k
        apply shape_ext_at _ (d.rename (exchange _ k)).toHasType (e.rename (exchange _ k)).toHasType
        intro s
        obtain ⟨dopen⟩ := Derivation.ofHasType (s.open_typed (d.rename (exchange _ k)).toHasType)
        obtain ⟨eopen⟩ := Derivation.ofHasType (s.open_typed (e.rename (exchange _ k)).toHasType)
        refine ih (nonAtoms (s.extend (removeSlot (β.snoc B) k)).2) ?_ rfl dopen eopen ?_
        · rw [nonAtoms_extend]
          omega
        · intro ρ hρ hin
          rw [crun_open_pull hpa s _ dopen, crun_open_pull hpa s _ eopen, crun_rename_pull,
            crun_rename_pull]
          exact eq _ (separated_pull _ (exchange_injective _ k)
            (separated_pull _ (up_injective _ (weaken_injective s _) _)
              (separated_snoc hk hρ _)))
            (inputEnv_pull _ (inputEnv_pull _ (inputEnv_snoc hk hin _)))

/-- Equal code-model runs at every separated input environment reflect at
every bound context: only environments whose atom slots carry pairwise
distinct input generators are needed. -/
theorem abortEquiv_of_crun_inputs (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → InputEnv ρ → crun pe d ρ = crun pe e ρ) :
    AbortEquiv pe Γ₀ Γ t u A :=
  reflect_count_inputs hpa _ rfl d e eq

/-- Equal code-model runs at every separated input reflect at every bound
context: only environments whose atom slots carry pairwise distinct codes are
needed. -/
theorem abortEquiv_of_crun_separated (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → crun pe d ρ = crun pe e ρ) :
    AbortEquiv pe Γ₀ Γ t u A :=
  reflect_count hpa _ rfl d e eq

/-- Equal code-model runs at every input reflect at every bound context. -/
theorem abortEquiv_of_crun_general (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (eq : ∀ ρ : BoundEnv (CVal α Φ) Γ, crun pe d ρ = crun pe e ρ) : AbortEquiv pe Γ₀ Γ t u A :=
  reflect_count hpa _ rfl d e (fun ρ _ => eq ρ)

/-- Completeness with declared-pure atom results, at every bound context. -/
theorem abortEquiv_iff_validAt_general (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    AbortEquiv pe Γ₀ Γ t u A ↔ ValidAt pe d e :=
  ⟨validAt_of_abortEquiv d e,
    fun h => abortEquiv_of_crun_general hpa d e (PureAtomProofs.crun_of_validAt hpa h)⟩

section Named

open CategoryTheory
open LocallyNameless (HasType)
open LetIter.Semantics.Categorical (denote_abortEquiv_of_coherent_shared_tensor)
open LetIter.Semantics.Categorical.Syntactic
  (RepairedNamedLocallySmallValidity RepairedLocallySmallValidity
    abortEquiv_iff_repairedLocallySmallValidity)
open LetIter.Semantics.Categorical.Syntactic.NamedContext
  (closeDerivation denote_eq_iff_closed typingCoherent_named_of_closing
    typingCoherent_empty_of_named)

universe w

variable {ν : Type w} [DecidableEq ν] {Γ : Ctx ν (Ty α)}

/-- Named and closed repaired LetIter validity agree at any purity test. -/
theorem named_iff_closed_at {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : LetIter.LocallyNameless.Tm ν Φ n} {A : Ty α}
    (da : LetIter.LocallyNameless.Derivation Φ Γ β a A)
    (db : LetIter.LocallyNameless.Derivation Φ Γ β b A) :
    RepairedNamedLocallySmallValidity pe da db ↔
      RepairedLocallySmallValidity pe (closeDerivation da) (closeDerivation db) := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mp
      (h J M (typingCoherent_named_of_closing J M coherent) shared pureInstr)
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
    exact (denote_eq_iff_closed J M da db).mpr
      (h J M (typingCoherent_empty_of_named J M coherent) shared pureInstr)

/-- Native repaired equations at a named context are sound for named validity. -/
theorem namedValidAt_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n}
    {A : Ty α} (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A)
    (h : AbortEquiv pe Γ β t u A) : NamedValidAt pe d e := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coherent shared pureInstr
  exact denote_abortEquiv_of_coherent_shared_tensor J M coherent shared pureInstr
    h.toLetIter (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)

/-- With declared-pure atom results, named validity at `pe` is the ambient
relation at `pe`. -/
theorem namedValidAt_iff_ambientAt (hpa : PureProduct (α := α) (Φ := Φ) pe) {n : Nat}
    {β : BoundCtx (Ty α) n} {t u : Tm ν Φ n} {A : Ty α}
    (d : Derivation Φ Γ β t A) (e : Derivation Φ Γ β u A) :
    NamedValidAt pe d e ↔ AmbientAt pe Γ β t u A := by
  obtain ⟨dc⟩ := Derivation.ofHasType (Named.NamedProofs.closeHasType d.toHasType)
  obtain ⟨ec⟩ := Derivation.ofHasType (Named.NamedProofs.closeHasType e.toHasType)
  unfold NamedValidAt AmbientAt
  rw [named_iff_closed_at, ← abortEquiv_iff_repairedLocallySmallValidity,
    ← Named.NamedProofs.embed_closeTm, ← Named.NamedProofs.embed_closeTm,
    abortEquiv_iff_repairedLocallySmallValidity pe (Morphism.CaseIter.derivation dc)
      (Morphism.CaseIter.derivation ec)]
  exact (abortEquiv_iff_validAt_general hpa dc ec).symm

end Named

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedProofs
