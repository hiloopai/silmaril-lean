module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Bound.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Monadic

/-! # Proofs: visible length bounds for loop-free runs -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open Silmaril.Semantics.NondeterministicTrace
open Silmaril.Isotope.Semantics (BoundEnv FreeEnv InstructionModel ProductModel UnitModel CoproductModel EmptyModel)

section Generic

variable {E T : Type}

theorem Bounded.mono {A : Type} {n m : Nat} {p : Tagged (FreeMonoid E) T A} (h : Bounded n p) (hnm : n ≤ m) :
    Bounded m p :=
  fun o ho => (h o ho).trans hnm

theorem bounded_pure {A : Type} (a : A) : Bounded 0 (pure a : Tagged (FreeMonoid E) T A) := by
  intro o ho
  have e : o = (Except.ok a, 1) := ho
  subst e
  rfl

theorem Bounded.bind {A B : Type} {n m : Nat} {p : Tagged (FreeMonoid E) T A} {k : A → Tagged (FreeMonoid E) T B}
    (hp : Bounded n p) (hk : ∀ a, Bounded m (k a)) : Bounded (n + m) (p >>= k) := by
  rintro ⟨r, w⟩ ho
  rcases Tagged.mem_bind.mp ho with ⟨t, -, he⟩ | ⟨a, u, v, hu, hv, rfl⟩
  · exact (hp _ he).trans (Nat.le_add_right _ _)
  · change (u * v).toList.length ≤ n + m
    rw [FreeMonoid.toList_mul, List.length_append]
    exact Nat.add_le_add (hp _ hu) (hk a _ hv)

end Generic

section Model

variable {τ : Type} [TypeFormers τ] {Φ ν E T : Type} [HasTy Φ τ] [DecidableEq ν] (D : τ → Type)
  [ProductModel D] [UnitModel D] [CoproductModel D] [EmptyModel D]
  (M : InstructionModel D Φ (Tagged (FreeMonoid E) T))

/-- **Loop-free runs record boundedly many events**, in any model whose
primitives record at most one event each. -/
theorem denote_bounded_proof (hM : ∀ f x, Bounded 1 (M.eval f x)) {Γ : Ctx ν τ} :
    {n : Nat} → {β : BoundCtx τ n} → {t : LetCase.LocallyNameless.Tm ν Φ n} → {A : τ} →
    (d : LetCase.LocallyNameless.Derivation Φ Γ β t A) → (γ : FreeEnv D Γ) → (ρ : BoundEnv D β) →
    Bounded (opCount t) (d.denote D M γ ρ)
  | _, _, _, _, .fv _, _, _ => bounded_pure _
  | _, _, _, _, .bv, _, _ => bounded_pure _
  | _, _, _, _, .op ha, γ, ρ => (denote_bounded_proof hM ha γ ρ).bind fun _ => hM _ _
  | _, _, _, _, .let₁ ha hb, γ, ρ => (denote_bounded_proof hM ha γ ρ).bind fun _ => denote_bounded_proof hM hb γ _
  | _, _, _, _, .unit, _, _ => bounded_pure _
  | _, _, _, _, .pair ha hb, γ, ρ =>
    ((denote_bounded_proof hM ha γ ρ).bind fun _ =>
      ((denote_bounded_proof hM hb γ ρ).bind fun _ => bounded_pure _)).mono (by simp [opCount])
  | _, _, _, _, .let₂ ha hc, γ, ρ => (denote_bounded_proof hM ha γ ρ).bind fun _ => denote_bounded_proof hM hc γ _
  | _, _, _, _, .inl ha, γ, ρ => ((denote_bounded_proof hM ha γ ρ).bind fun _ => bounded_pure _).mono (by simp [opCount])
  | _, _, _, _, .inr hb, γ, ρ => ((denote_bounded_proof hM hb γ ρ).bind fun _ => bounded_pure _).mono (by simp [opCount])
  | _, _, _, _, .case he hl hr, γ, ρ => by
    refine (denote_bounded_proof hM he γ ρ).bind fun e => ?_
    split
    · exact (denote_bounded_proof hM hl γ _).mono (le_max_left _ _)
    · exact (denote_bounded_proof hM hr γ _).mono (le_max_right _ _)
  | _, _, _, _, .abort ha, γ, ρ =>
    ((denote_bounded_proof hM ha γ ρ).bind (m := 0) fun z => (EmptyModel.emptyEquiv (D := D) z).elim).mono (by simp [opCount])

end Model

section Choice

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice ChoiceTotal choiceModel mrun pending)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

theorem bounded_pending (f : Φ) (x : CVal α Φ (instrSrc (τ := Ty α) f)) : Bounded 1 (pending f x) := by
  rintro ⟨r, w⟩ ho
  rcases ho with h | ⟨y, h⟩
  · cases h
    exact Nat.zero_le _
  · cases h
    exact le_refl _

theorem choiceModel_bounded (f : Φ) (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    Bounded 1 ((choiceModel pe ch).eval f x) := by
  unfold choiceModel
  dsimp only
  split
  · split
    · exact (bounded_pure _).mono (Nat.zero_le _)
    · exact bounded_pending f x
  · exact bounded_pending f x

theorem mrun_bounded_proof {n : Nat} {β : BoundCtx (Ty α) n} {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : Ty α}
    (d : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (ρ : BoundEnv (CVal α Φ) β) : Bounded (opCount t) (mrun (choiceModel pe ch) d ρ) :=
  denote_bounded_proof (CVal α Φ) (choiceModel pe ch) choiceModel_bounded d _ ρ

theorem obs_embed_bounded_proof (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : LetCase.LocallyNameless.Tm Empty Φ n} {A : Ty α}
    (d : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A) (ρ : BoundEnv (CVal α Φ) β) :
    ∀ o ∈ obs A (runTm (choicePrimitive pe ch) (encEnv ρ) (Morphism.CaseIter.embed t)),
      o.2.toList.length ≤ opCount t := by
  rw [irun_obs htot (Morphism.CaseIter.derivation d)]
  have e : irun (choiceModel pe ch) (Morphism.CaseIter.derivation d) ρ = mrun (choiceModel pe ch) d ρ :=
    Morphism.CaseIter.denote_derivation _ _ d _ ρ
  rw [e]
  exact mrun_bounded_proof d ρ

theorem not_abortEquiv_embed_proof [DecidableEq α] (htot : ChoiceTotal pe ch) {n : Nat} {β : BoundCtx (Ty α) n}
    {a : ITm Empty Φ n} {A : Ty α} (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (ρ : BoundEnv (CVal α Φ) β)
    (hunb : ∀ N : Nat, ∃ o ∈ obs A (runTm (choicePrimitive pe ch) (encEnv ρ) a), N < o.2.toList.length)
    {u : LetCase.LocallyNameless.Tm Empty Φ n}
    (hu : LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α)) β u A) :
    ¬ LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a (Morphism.CaseIter.embed u) A := by
  intro h
  obtain ⟨du⟩ := LetCase.LocallyNameless.Derivation.ofHasType hu
  have e := obs_eq_of_abortEquiv htot da (Morphism.CaseIter.derivation du) h ρ
  obtain ⟨o, ho, hlt⟩ := hunb (opCount u)
  rw [e] at ho
  exact absurd (obs_embed_bounded_proof htot du ρ o ho) (Nat.not_le.mpr hlt)

end Choice

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
