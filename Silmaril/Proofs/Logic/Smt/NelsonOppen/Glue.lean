module

public import Silmaril.Logic.Smt.NelsonOppen.Glue.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

public section

namespace Silmaril.Proofs.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples Silmaril.Logic.Smt.NelsonOppen

theorem eval_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) {k : Nat} {Γ : Fin k → Sg.S}
    (ρ : ∀ i, M.carrier (Γ i)) {s : Sg.S} (t : EQ.Term Sg.toSignature Γ s) :
    t.eval (transport M e).toAlgebra (fun i => e (Γ i) (ρ i)) =
      e s (t.eval M.toAlgebra ρ) := by
  induction t with
  | var i => rfl
  | @app n w s o args ih =>
    change e s (M.op o (fun j => (e (w j)).symm
      ((args j).eval (transport M e).toAlgebra (fun i => e (Γ i) (ρ i))))) =
        e s (M.op o (fun j => (args j).eval M.toAlgebra ρ))
    simp only [ih, Equiv.symm_apply_apply]

private theorem equiv_heq {S : Type} {A B : S → Type} (e : ∀ s, A s ≃ B s)
    {s t : S} (h : s = t) (x : A s) (y : A t) :
    HEq (e s x) (e t y) ↔ HEq x y := by
  subst t
  exact ⟨fun h => heq_of_eq ((e s).injective (eq_of_heq h)),
    fun h => heq_of_eq (congrArg (e s) (eq_of_heq h))⟩

theorem formula_holds_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) {k : Nat} {Γ : Fin k → Sg.S}
    (φ : FOL.Formula Sg Γ) (ρ : ∀ i, M.carrier (Γ i)) :
    φ.Holds (transport M e) (fun i => e (Γ i) (ρ i)) ↔ φ.Holds M ρ := by
  induction φ with
  | eq t u =>
    simp only [FOL.Formula.Holds, eval_transport]
    exact (e _).injective.eq_iff
  | @rel k Γ n w r args =>
    change M.rel r (fun j => (e (w j)).symm
      ((args j).eval (transport M e).toAlgebra (fun i => e (Γ i) (ρ i)))) ↔
        M.rel r (fun j => (args j).eval M.toAlgebra ρ)
    simp only [eval_transport, Equiv.symm_apply_apply]
  | tt => exact Iff.rfl
  | not φ ih => exact not_congr (ih ρ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ ρ) (ihψ ρ)
  | @all k Γ Δ h φ ih =>
    simp only [FOL.Formula.Holds]
    have sorts (i : Fin k) : Δ i.succ = Γ i := congrFun h i
    constructor
    · intro holds σ agrees
      exact (ih σ).1 (holds (fun i => e (Δ i) (σ i))
        (fun i => (equiv_heq e (sorts i) _ _).2 (agrees i)))
    · intro holds τ agrees
      let σ (i : Fin (k + 1)) := (e (Δ i)).symm (τ i)
      have mapped : (fun i => e (Δ i) (σ i)) = τ :=
        funext fun i => (e (Δ i)).apply_symm_apply (τ i)
      have hσ : ∀ i, HEq (σ i.succ) (ρ i) := by
        intro i
        apply (equiv_heq e (sorts i) _ _).1
        rw [show e (Δ i.succ) (σ i.succ) = τ i.succ from congrFun mapped i.succ]
        exact agrees i
      rw [← mapped]
      exact (ih σ).2 (holds σ hσ)

theorem sentence_holds_transport {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) (φ : FOL.Sentence Sg) :
    φ.Holds (transport M e) ↔ φ.Holds M := by
  have h := formula_holds_transport M e φ.formula (fun i => i.elim0)
  have empty :
      (fun i : Fin 0 => e (φ.ctx i) (Fin.elim0 i)) = (fun i => Fin.elim0 i) :=
    funext (fun i => i.elim0)
  rw [empty] at h
  exact h

theorem models_transport_iff {Sg : FOL.Signature} (M : FOL.Structure Sg) {C : Sg.S → Type}
    (e : ∀ s, M.carrier s ≃ C s) (T : Set (FOL.Sentence Sg)) :
    transport M e ∈ (FOL.room Sg).modelsOf T ↔ M ∈ (FOL.room Sg).modelsOf T :=
  ⟨fun h φ hφ => (sentence_holds_transport M e φ).1 (h φ hφ),
    fun h φ hφ => (sentence_holds_transport M e φ).2 (h φ hφ)⟩

theorem models_glue_iff {S : Type} {L R : Language S} (M : FOL.Structure L.toFOL)
    (N : FOL.Structure R.toFOL) (e : ∀ s, N.carrier s ≃ M.carrier s)
    (T : Set (FOL.Sentence L.toFOL)) (U : Set (FOL.Sentence R.toFOL)) :
    glue M N e ∈ (FOL.room (L.sum R).toFOL).modelsOf
      (FOL.Sentence.map (L.inl R) '' T ∪ FOL.Sentence.map (L.inr R) '' U) ↔
    M ∈ (FOL.room L.toFOL).modelsOf T ∧ N ∈ (FOL.room R.toFOL).modelsOf U := by
  rw [(FOL.room (L.sum R).toFOL).modelsOf_union]
  change glue M N e ∈ (FOL.room (L.sum R).toFOL).modelsOf ((FOL.corridor (L.inl R)).sen '' T) ∧
    glue M N e ∈ (FOL.room (L.sum R).toFOL).modelsOf ((FOL.corridor (L.inr R)).sen '' U) ↔ _
  rw [← (FOL.corridor (L.inl R)).preimage_modelsOf T,
    ← (FOL.corridor (L.inr R)).preimage_modelsOf U]
  change (_ ∧ transport N e ∈ (FOL.room R.toFOL).modelsOf U) ↔ _
  exact and_congr Iff.rfl (models_transport_iff N e U)

private theorem exists_equiv_align_fin {A B : Type} (e : A ≃ B) {k : Nat} (a : Fin k → A)
    (b : Fin k → B) (pattern : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ f : A ≃ B, ∀ i, f (a i) = b i := by
  classical
  induction k with
  | zero => exact ⟨e, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i j => pattern i.succ j.succ)
    refine ⟨f.trans (Equiv.swap (f (a 0)) (b 0)), fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · exact Equiv.swap_apply_left _ _
    · have tail : f (a j.succ) = b j.succ := hf j
      change Equiv.swap (f (a 0)) (b 0) (f (a j.succ)) = b j.succ
      rw [tail]
      by_cases same : b j.succ = b 0
      · have head : f (a 0) = b 0 :=
          (congrArg f ((pattern _ _).2 same).symm).trans (tail.trans same)
        rw [head, Equiv.swap_self]
        rfl
      · refine Equiv.swap_apply_of_ne_of_ne (fun h => same ?_) same
        exact (pattern _ _).1 (f.injective (tail.trans h))

private theorem cast_eq_iff_heq {S : Type} {C : S → Type} {s t u : S}
    (hs : s = u) (ht : t = u) (x : C s) (y : C t) :
    (hs ▸ x : C u) = (ht ▸ y : C u) ↔ HEq x y := by
  subst s
  subst t
  exact ⟨heq_of_eq, eq_of_heq⟩

theorem exists_equiv_align {S : Type} {A B : S → Type} (e : ∀ s, A s ≃ B s)
    {k : Nat} {Γ : Fin k → S} (ρ : ∀ i, A (Γ i)) (τ : ∀ i, B (Γ i))
    (pattern : ∀ i j, Γ i = Γ j → (HEq (ρ i) (ρ j) ↔ HEq (τ i) (τ j))) :
    ∃ f : ∀ s, A s ≃ B s, ∀ i, f (Γ i) (ρ i) = τ i := by
  have each (s : S) : ∃ f : A s ≃ B s, ∀ (i : Fin k) (hi : Γ i = s),
      f (hi ▸ ρ i) = (hi ▸ τ i) := by
    let I := {i : Fin k // Γ i = s}
    let finiteI : Finite I := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨n, ⟨index⟩⟩ := Finite.exists_equiv_fin I
    let a (i : I) : A s := i.property ▸ ρ i.val
    let b (i : I) : B s := i.property ▸ τ i.val
    have same (i j : I) : a i = a j ↔ b i = b j :=
      (cast_eq_iff_heq (C := A) i.property j.property _ _).trans
        ((pattern i.val j.val (i.property.trans j.property.symm)).trans
          (cast_eq_iff_heq (C := B) i.property j.property _ _).symm)
    obtain ⟨f, hf⟩ := exists_equiv_align_fin (e s) (a ∘ index.symm) (b ∘ index.symm)
      (fun i j => same (index.symm i) (index.symm j))
    exact ⟨f, fun i hi => by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hf (index ⟨i, hi⟩)⟩
  exact ⟨fun s => (each s).choose, fun i => (each (Γ i)).choose_spec i rfl⟩

end Silmaril.Proofs.Logic.Smt.NelsonOppen
