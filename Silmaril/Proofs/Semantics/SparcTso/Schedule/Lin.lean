module

public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Order
public import Mathlib.Data.List.OfFn
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Finite.Sum
public import Silmaril.Semantics.StrictOrderExtension.Defs

/-!
# Corrected Lemma 4.5 and `U(s(P,L)) ≅ P`

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

* `exists_lin`: sorting the events of `s(P,L)` by `key`, ties broken by an
  arbitrary injection into `ℕ`, gives a linearisation. Identified events have keys
  `(rk e, 1, 0)`, so the linearisation orders them as `L` does.
* `unbufferIso`: `U(s(P,L))` keeps exactly the events `(0,p)`, relabelled back, and
  `schedLt_inl_iff` says their order is `<_P`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w} {P : TPomset Loc Val} {T : P.E → P.E → Prop}

theorem rk_lt_iff [Finite P.E] (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
    (htot : StrictOrderExtension.Total T) {a b : P.E} : rk T a < rk T b ↔ T a b := by
  refine ⟨fun h => ?_, rk_lt hirr htr⟩
  by_contra hab
  by_cases he : a = b
  · subst he; exact Nat.lt_irrefl _ h
  · rcases htot a b he with h' | h'
    · exact hab h'
    · exact Nat.lt_asymm h (rk_lt hirr htr h')

theorem key_ident (p : P.E) : key P T (ident P p) = (rk T p, 1, 0) := by
  unfold ident
  by_cases hp : (P.label p).IsWrite <;> simp [hp, key]

/-! ## Sorting a finite type by an injective key -/

section Sorting

variable {α : Type} [Finite α] (R : α → α → Prop) (Rirr : ∀ a, ¬ R a a)
  (Rtr : ∀ {a b c}, R a b → R b c → R a c) (Rtot : StrictOrderExtension.Total R)

/-- Position in a strict total order on a finite type. -/
noncomputable def pos (a : α) : Fin (Nat.card α) :=
  ⟨Set.ncard {b | R b a}, Set.ncard_lt_card fun h => Rirr a (Set.eq_univ_iff_forall.1 h a)⟩

include Rirr Rtr in
theorem pos_lt {a b : α} (h : R a b) : pos R Rirr a < pos R Rirr b :=
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun _ hc => Rtr hc h).2 ⟨a, h, Rirr a⟩)

include Rtr Rtot in
theorem pos_injective : Function.Injective (pos R Rirr) := by
  intro a b h
  by_contra hab
  rcases Rtot a b hab with h' | h'
  · exact (pos_lt R Rirr Rtr h').ne h
  · exact (pos_lt R Rirr Rtr h').ne h.symm

include Rtr Rtot in
theorem pos_lt_iff {a b : α} : pos R Rirr a < pos R Rirr b ↔ R a b := by
  refine ⟨fun h => ?_, pos_lt R Rirr Rtr⟩
  by_contra hab
  by_cases he : a = b
  · subst he; exact lt_irrefl _ h
  · rcases Rtot a b he with h' | h'
    · exact hab h'
    · exact lt_asymm h (pos_lt R Rirr Rtr h')

/-- The enumeration of `α` in `R`-order. -/
noncomputable def enum : Fin (Nat.card α) ≃ α :=
  (Equiv.ofBijective _ ((pos_injective R Rirr Rtr Rtot).bijective_of_nat_card_le
    (by simp))).symm

end Sorting

/-! ## The linearisation -/

section Tie

variable (P) [Finite P.E]

/-- An injection of the events of `s(P,L)` into `ℕ`, for tie-breaking. -/
instance : Finite (Ev P) :=
  inferInstanceAs (Finite (P.E ⊕ _))

noncomputable def idx : Ev P → ℕ :=
  fun a => ((Finite.exists_equiv_fin (Ev P)).choose_spec.some a).val

theorem idx_injective : Function.Injective (idx P) := fun _ _ h =>
  (Finite.exists_equiv_fin (Ev P)).choose_spec.some.injective (Fin.ext h)

/-- The total order used to sort `s(P,L)`. -/
def SortLt (T : P.E → P.E → Prop) (a b : Ev P) : Prop :=
  KLt (key P T a) (key P T b) ∨ (key P T a = key P T b ∧ idx P a < idx P b)

end Tie

section Lin

variable [Finite P.E] (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hskip : SkipOp P T)
  (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
  (htot : StrictOrderExtension.Total T)

theorem sortLt_irrefl (a : Ev P) : ¬ SortLt P T a a := by
  rintro (h | ⟨_, h⟩)
  · exact kLt_irrefl _ h
  · exact Nat.lt_irrefl _ h

theorem sortLt_trans {a b c : Ev P} (h₁ : SortLt P T a b) (h₂ : SortLt P T b c) :
    SortLt P T a c := by
  rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
  · exact Or.inl (kLt_trans h₁ h₂)
  · exact Or.inl (e₂ ▸ h₁)
  · exact Or.inl (e₁ ▸ h₂)
  · exact Or.inr ⟨e₁.trans e₂, Nat.lt_trans h₁ h₂⟩

theorem sortLt_total : StrictOrderExtension.Total (SortLt P T) := by
  intro a b hab
  have hi : idx P a ≠ idx P b := fun h => hab (idx_injective P h)
  by_cases he : key P T a = key P T b
  · rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact Or.inl (Or.inr ⟨he, h⟩)
    · exact Or.inr (Or.inr ⟨he.symm, h⟩)
  · simp only [SortLt, KLt]
    generalize key P T a = ka at he
    generalize key P T b = kb at he
    obtain ⟨a₁, a₂, a₃⟩ := ka
    obtain ⟨b₁, b₂, b₃⟩ := kb
    simp only [Prod.mk.injEq] at he ⊢
    omega

/-- The enumeration of `s(P,L)` by `SortLt`. -/
noncomputable def schedEnum (P : TPomset Loc Val) [Finite P.E] (T : P.E → P.E → Prop) :
    Fin (Nat.card (Ev P)) ≃ Ev P :=
  enum (SortLt P T) sortLt_irrefl sortLt_trans sortLt_total

theorem schedEnum_symm_lt_iff {a b : Ev P} :
    (schedEnum P T).symm a < (schedEnum P T).symm b ↔ SortLt P T a b := by
  simp only [schedEnum, enum, Equiv.symm_symm, Equiv.ofBijective_apply]
  exact pos_lt_iff _ _ sortLt_trans sortLt_total

include hpo hL hskip hirr htr in
theorem schedEnum_mono {i j : Fin (Nat.card (Ev P))}
    (h : SchedLt P T (schedEnum P T i) (schedEnum P T j)) : i < j := by
  have := (schedEnum_symm_lt_iff (P := P) (T := T)).2
    (Or.inl (transGen_key hpo hL hskip hirr htr h))
  simpa using this

include hirr htr htot in
theorem schedEnum_ident_lt_iff {p p' : P.E} :
    (schedEnum P T).symm (ident P p) < (schedEnum P T).symm (ident P p') ↔ T p p' := by
  rw [schedEnum_symm_lt_iff, ← rk_lt_iff hirr htr htot]
  simp only [SortLt, KLt, key_ident]
  constructor
  · rintro (h | ⟨he, h⟩)
    · omega
    · have he' : rk T p = rk T p' := (Prod.mk.inj he).1
      by_cases hpp : p = p'
      · subst hpp; exact absurd h (Nat.lt_irrefl _)
      · rcases htot p p' hpp with h' | h'
        · exact rk_lt hirr htr h'
        · exact absurd he' (rk_lt hirr htr h').ne'
  · intro h; exact Or.inl (Or.inl h)

include hpo hL hskip hirr htr htot in
theorem exists_lin (hsirr : ∀ a, ¬ SchedLt P T a a) :
    ∃ (Λ : List (Act Loc Val)) (f : Fin Λ.length ≃ (sched P T hsirr).E),
      (∀ i, (sched P T hsirr).label (f i) = Λ.get i) ∧
      (∀ i j, (sched P T hsirr).lt (f i) (f j) → i < j) ∧
      ∀ p p', T p p' ↔ f.symm (ident P p) < f.symm (ident P p') := by
  refine ⟨List.ofFn fun i => label P (schedEnum P T i),
    (finCongr List.length_ofFn).trans (schedEnum P T), fun i => ?_, fun i j h => ?_,
    fun p p' => ?_⟩
  · simp only [List.get_ofFn]; rfl
  · exact schedEnum_mono hpo hL hskip hirr htr h
  · rw [← schedEnum_ident_lt_iff hirr htr htot]
    exact Iff.rfl

end Lin

/-! ## `U(s(P,L)) ≅ P` -/

theorem buffer_not_write (hpo : ∀ e, (P.label e).IsPo) (p : P.E) :
    ¬ ((P.label p).buffer).IsWrite := by
  have := hpo p
  cases h : P.label p <;> simp_all [Act.buffer, Act.IsWrite, Act.IsPo]

theorem unbuffer_buffer (hpo : ∀ e, (P.label e).IsPo) (p : P.E) :
    Act.unbuffer ((P.label p).buffer) = P.label p := by
  have := hpo p
  cases h : P.label p <;> simp_all [Act.buffer, Act.unbuffer, Act.IsPo]

/-- The events of `U(s(P,L))` are the events `(0,p)`. -/
def unbufferEquiv (hpo : ∀ e, (P.label e).IsPo) (hirr : ∀ a, ¬ SchedLt P T a a) :
    (unbuffer (sched P T hirr)).E ≃ P.E where
  toFun
    | ⟨.inl p, _⟩ => p
    | ⟨.inr w, h⟩ => absurd w.2 h
  invFun p := ⟨.inl p, buffer_not_write hpo p⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr w, h⟩ => absurd w.2 h
  right_inv _ := rfl

def unbufferIso (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hS : AxS P T)
    (hF : AxF P T) (hskip : SkipOp P T) (hTirr : ∀ a, ¬ T a a)
    (htr : ∀ {a b c}, T a b → T b c → T a c) (hirr : ∀ a, ¬ SchedLt P T a a) :
    Iso (unbuffer (sched P T hirr)) P where
  toEquiv := unbufferEquiv hpo hirr
  lt_iff
    | ⟨.inl _, _⟩, ⟨.inl _, _⟩ => (schedLt_inl_iff hpo hL hS hF hskip hTirr htr).symm
    | ⟨.inr w, h⟩, _ => absurd w.2 h
    | ⟨.inl _, _⟩, ⟨.inr w, h⟩ => absurd w.2 h
  label_eq
    | ⟨.inl p, _⟩ => (unbuffer_buffer hpo p).symm
    | ⟨.inr w, h⟩ => absurd w.2 h

end Silmaril.Proofs.Semantics.SparcTso.Schedule
