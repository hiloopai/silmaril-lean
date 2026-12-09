module

public import Silmaril.Proofs.Semantics.SparcTso.Phased.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Basic.Finite.Sigma

/-!
# SPARC TSO phased executions: termination and finiteness (sequence reading)
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Phased

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Phased
open Silmaril.Semantics.Pomset

universe u v w s

/-! ## Order facts -/

section Order

variable {L : Type v}

theorem isLinear_of_iso {P : Pomset.{u} L} {Q : Pomset.{w} L} (e : Iso P Q) (h : P.IsLinear) :
    Q.IsLinear := by
  intro a b
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective a
  obtain ⟨b, rfl⟩ := e.toEquiv.surjective b
  rcases h a b with (rfl | h) | h
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr ((e.lt_iff a b).2 h))
  · exact Or.inr ((e.lt_iff b a).2 h)

theorem isLinear_ofStream (f : ℕ → L) : (ofStream f).IsLinear := by
  rintro ⟨a⟩ ⟨b⟩
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr h

theorem finiteHeight_ofStream (f : ℕ → L) : (ofStream f).FiniteHeight := by
  rintro ⟨b⟩
  refine Finite.of_injective (fun x : (ofStream f).below ⟨b⟩ =>
    (⟨x.1.down, x.2⟩ : Fin b)) ?_
  rintro ⟨⟨a⟩, _⟩ ⟨⟨c⟩, _⟩ h
  have : a = c := congrArg Fin.val h
  subst this; rfl

/-- A strictly increasing sequence never stays in a finite set. -/
theorem not_strictMono_finite {P : Pomset.{u} L} (r : ℕ → P.E) (hr : ∀ i, P.lt (r i) (r (i + 1)))
    (S : Set P.E) (hS : Finite S) (hin : ∀ i, r i ∈ S) : False := by
  have hlt : ∀ i k, P.lt (r i) (r (i + k + 1)) := by
    intro i k
    induction k with
    | zero => exact hr i
    | succ k ih => exact P.lt_trans ih (hr _)
  have hinj : Function.Injective fun i => (⟨r i, hin i⟩ : S) := by
    intro i j hij
    have hij : r i = r j := congrArg Subtype.val hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hlt i (j - i - 1)
      rw [show i + (j - i - 1) + 1 = j by omega, ← hij] at this
      exact P.lt_irrefl _ this
    · have := hlt j (i - j - 1)
      rw [show j + (i - j - 1) + 1 = i by omega, hij] at this
      exact P.lt_irrefl _ this
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

end Order

/-! ## Termination for flattened linear pomsets of finite pomsets -/

variable {Loc : Type v} {Val : Type w}

theorem terminationAxiom_flatten (E : Pomset.{0} (TPomset Loc Val)) (hlin : E.IsLinear)
    (hfh : E.FiniteHeight) (hfin : ∀ e, Finite (E.label e).E) :
    TerminationAxiom (flatten E) := by
  rintro ⟨e₀, a⟩ x v - r hread hr
  by_contra hno
  simp only [not_exists] at hno
  -- Every read lies in a phase at or below `e₀`.
  have hbelow : ∀ j, (r j).1 ∈ E.lowerClosure e₀ := by
    intro j
    rcases hlin (r j).1 e₀ with h | h
    · exact h
    · exact absurd (Or.inl h) (hno j)
  have hfinS : Finite {y : (flatten E).E | y.1 ∈ E.lowerClosure e₀} := by
    have : Finite (E.lowerClosure e₀) := by
      have := hfh e₀
      have hb : (E.below e₀).Finite := Set.toFinite _
      have : E.lowerClosure e₀ ⊆ insert e₀ (E.below e₀) := by
        rintro y (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr h
      exact ((hb.insert e₀).subset this).to_subtype
    have := fun y : E.lowerClosure e₀ => hfin y.1
    have : Finite (Σ y : E.lowerClosure e₀, (E.label y.1).E) := inferInstance
    refine Finite.of_injective (fun y : {y : (flatten E).E | y.1 ∈ E.lowerClosure e₀} =>
      (⟨⟨y.1.1, y.2⟩, y.1.2⟩ : Σ y : E.lowerClosure e₀, (E.label y.1).E)) ?_
    rintro ⟨⟨e, a⟩, _⟩ ⟨⟨e', a'⟩, _⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    simp only [Subtype.mk.injEq] at h₁
    subst h₁
    simp at h₂
    subst h₂
    rfl
  exact not_strictMono_finite r hr _ hfinS hbelow

/-! ## The sequence reading -/

variable {S : Type s} (Exec : TPomset Loc Val → Set (S × S)) (upd : S → S → S)

theorem listChain_valid : ∀ {σ : S} {ts : List (Triple Loc Val S)}, ListChain Exec upd σ ts →
    ∀ t ∈ ts, ValidPhase Exec t
  | _, [], h => h.elim
  | _, [_], ⟨_, hv⟩ => by
      intro t ht
      simp only [List.mem_singleton] at ht
      exact ht ▸ hv
  | _, _ :: _ :: _, ⟨_, hv, hrest⟩ => by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hv
      · exact listChain_valid hrest t ht

/-- Every phase of a sequence-reading phased execution is valid. -/
theorem labels_valid {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    ∀ e, ValidPhase Exec (E.label e) := by
  intro e
  rcases h with ⟨ts, hts, ⟨f⟩⟩ | ⟨t, ht, ⟨f⟩⟩
  · rw [← f.label_eq e]
    exact listChain_valid Exec upd hts _ (List.get_mem _ _)
  · rw [← f.label_eq e]
    exact (ht.2 _).1

theorem linear_finiteHeight {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    E.IsLinear ∧ E.FiniteHeight := by
  rcases h with ⟨ts, -, ⟨f⟩⟩ | ⟨t, -, ⟨f⟩⟩
  · exact ⟨isLinear_of_iso f.symm (isLinear_ofList ts),
      FiniteHeight.of_iso f.symm (finiteHeight_ofList ts)⟩
  · exact ⟨isLinear_of_iso f.symm (isLinear_ofStream t),
      FiniteHeight.of_iso f.symm (finiteHeight_ofStream t)⟩

/-- `π₂(E)` satisfies the termination axiom for every sequence-reading phased execution. -/
theorem terminationAxiom_of_phasedSeq {σ : S} {E : EPomset Loc Val S}
    (h : PhasedSeq Exec upd σ E) : TerminationAxiom (proj E) :=
  terminationAxiom_flatten (relabel (fun t : Triple Loc Val S => t.2.1) E)
    (linear_finiteHeight Exec upd h).1
    (linear_finiteHeight Exec upd h).2 fun e => (labels_valid Exec upd h e).1

/-- When valid phases are non-empty, `E` is finite exactly when `π₂(E)` is. -/
theorem finite_iff_proj {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E)
    (hne : ∀ t, ValidPhase Exec t → Nonempty t.2.1.E) : Finite E.E ↔ Finite (proj E).E := by
  have hv := labels_valid Exec upd h
  constructor
  · intro hE
    have hfib : ∀ e : E.E, Finite (E.label e).2.1.E := fun e => (hv e).1
    exact @Finite.instSigma E.E (fun e => (E.label e).2.1.E) hE hfib
  · intro hP
    refine @Finite.of_injective _ (proj E).E hP (fun e : E.E =>
      (⟨e, Classical.choice (hne _ (hv e))⟩ : (proj E).E)) ?_
    intro a b hab
    exact congrArg Sigma.fst hab

/-- A single valid phase is a phased execution whose `π₂` is its pomset. -/
def projSingle (t : Triple Loc Val S) : Iso (proj (single.{0} t)) t.2.1 where
  toEquiv :=
    { toFun := fun x => x.2
      invFun := fun p => ⟨PUnit.unit, p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  lt_iff a b := by
    rcases a with ⟨⟨⟩, a⟩
    rcases b with ⟨⟨⟩, b⟩
    constructor
    · exact fun h => Or.inr ⟨rfl, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact h.elim
      · exact h
  label_eq _ := rfl

theorem phasedSeq_single {σ : S} {P : TPomset Loc Val} {τ : S} (hv : ValidPhase Exec (σ, P, τ)) :
    PhasedSeq Exec upd σ (single.{0} (σ, P, τ)) :=
  Or.inl ⟨[(σ, P, τ)], ⟨rfl, hv⟩, ⟨(ofListSingle _).symm⟩⟩

end Silmaril.Proofs.Semantics.SparcTso.Phased
