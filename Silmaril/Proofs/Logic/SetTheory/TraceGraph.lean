module

public import Silmaril.Logic.SetTheory.Trace.Graph.Defs
import Silmaril.Logic.SetTheory.Trace.Thms
import Silmaril.Logic.SetTheory.Coding.Thms

@[expose] public section

namespace Silmaril.Logic.SetTheory.Inductive.Trace.Graph.Proofs

open Silmaril.Logic.SetTheory.Inductive.Trace
open Silmaril.Logic.SetTheory.Inductive.Trace.Graph
open Silmaril.Logic.SetTheory.Inductive.Coding
open Formula

universe u

section
variable {M : Type u} [Membership M M] {n : Nat} (E : Fin n → M)

theorem eval_at1 (I : Formula 1) (v : Fin n) : (at1 I v).eval E ↔ Holds I Fin.elim0 (E v) := by
  rw [at1, eval_subst, Holds]
  have : E ∘ (fun _ : Fin 1 => v) = Fin.cons (E v) Fin.elim0 := by
    funext i
    refine Fin.cases ?_ (fun j => j.elim0) i
    rfl
  rw [this]

theorem eval_at2 (R : Formula 2) (c d : Fin n) :
    (at2 R c d).eval E ↔ Step R Fin.elim0 (E c) (E d) := by
  rw [at2, eval_subst, Step]
  have : E ∘ (Fin.cons d fun _ => c : Fin 2 → Fin n) = Fin.cons (E d) (Fin.cons (E c) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) i <;> rfl
  rw [this]
end

variable {n : Nat} (E : Fin n → ZFSet.{u})

theorem eval_totalAt (f s : Fin n) :
    (totalAt f s).eval E ↔
      ∀ i ∈ E s, ∃ v, ZFSet.pair i v ∈ E f ∧ ∀ v', ZFSet.pair i v' ∈ E f → v' = v := by
  simp only [totalAt, eval, eval_isEntryAt, Fin.cons_zero, Fin.cons_succ]

theorem eval_initAt (I : Formula 1) (f : Fin n) :
    (initAt I f).eval E ↔ ∀ v, ZFSet.pair ∅ v ∈ E f → Holds I Fin.elim0 v := by
  simp only [initAt, eval, eval_isEntryAt, eval_isEmptyAt, eval_at1, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun h => h ∅ rfl, fun h e he => he ▸ h⟩

theorem eval_finalAt (F : Formula 1) (f k : Fin n) :
    (finalAt F f k).eval E ↔ ∀ v, ZFSet.pair (E k) v ∈ E f → Holds F Fin.elim0 v := by
  simp only [finalAt, eval, eval_isEntryAt, eval_at1, Fin.cons_zero, Fin.cons_succ]

theorem eval_stepAt (R : Formula 2) (f k : Fin n) :
    (stepAt R f k).eval E ↔ ∀ i ∈ E k, ∀ a b, ZFSet.pair i a ∈ E f →
      ZFSet.pair (SetTheory.succ i) b ∈ E f → Step R Fin.elim0 a b := by
  simp only [stepAt, eval, eval_isEntryAt, eval_isSuccAt, eval_at2, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun h i hi a b ha hb => h i hi _ rfl a ha b hb,
    fun h i hi j hj a ha b hb => h i hi a b ha (hj ▸ hb)⟩

/-- The graph of `t` on the numerals `0, …, m`. -/
noncomputable def graph (t : Nat → ZFSet.{u}) : Nat → ZFSet.{u}
  | 0 => {ZFSet.pair (SetTheory.numeral 0) (t 0)}
  | m + 1 => insert (ZFSet.pair (SetTheory.numeral (m + 1)) (t (m + 1))) (graph t m)

theorem mem_graph (t : Nat → ZFSet.{u}) (m : Nat) (p : ZFSet.{u}) :
    p ∈ graph t m ↔ ∃ j ≤ m, p = ZFSet.pair (SetTheory.numeral j) (t j) := by
  induction m with
  | zero => simp [graph]
  | succ m ih =>
    rw [graph, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨m + 1, le_rfl, h⟩
      · exact ⟨j, Nat.le_succ_of_le hj, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact Or.inr ⟨j, Nat.le_of_lt_succ hj, h⟩
      · exact Or.inl h

theorem pair_mem_graph (t : Nat → ZFSet.{u}) (m : Nat) (a v : ZFSet.{u}) :
    ZFSet.pair a v ∈ graph t m ↔ ∃ j ≤ m, a = SetTheory.numeral j ∧ v = t j := by
  simp only [mem_graph, ZFSet.pair_inj]

theorem numeral_eq_numeral {i j : Nat} : SetTheory.numeral.{u} i = SetTheory.numeral j ↔ i = j :=
  SetTheory.numeral_injective.eq_iff

theorem holds_graphTrace (I : Formula 1) (R : Formula 2) (F : Formula 1) :
    Formula.holds (M := ZFSet.{u}) (graphTrace I R F) ↔
      ∃ (m : Nat) (x : ZFSet.{u}), Holds I Fin.elim0 x ∧
        Run (Step R Fin.elim0) (Holds F Fin.elim0) m x := by
  simp only [graphTrace, holds, eval, eval_isOmegaAt, eval_isSuccAt, eval_totalAt, eval_initAt,
    eval_finalAt, eval_stepAt, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨w, rfl, k, hk, f, s, rfl, htot, hinit, hfin, hstep⟩
    obtain ⟨m, rfl⟩ := SetTheory.mem_omega_iff.1 hk
    have hdom : ∀ i ≤ m, SetTheory.numeral i ∈ SetTheory.succ (SetTheory.numeral m) := fun i hi =>
      SetTheory.numeral_mem_numeral_of_lt (Nat.lt_succ_of_le hi)
    classical
    let t : Nat → ZFSet.{u} := fun i =>
      if h : ∃ v, ZFSet.pair (SetTheory.numeral i) v ∈ f then h.choose else ∅
    have ht : ∀ i ≤ m, ZFSet.pair (SetTheory.numeral i) (t i) ∈ f := by
      intro i hi
      obtain ⟨v, hv, -⟩ := htot _ (hdom i hi)
      have h : ∃ v, ZFSet.pair (SetTheory.numeral i) v ∈ f := ⟨v, hv⟩
      simp only [t, h, ↓reduceDIte]
      exact h.choose_spec
    refine ⟨m, t 0, hinit _ (ht 0 (Nat.zero_le _)), t, rfl, fun i hi => ?_, hfin _ (ht m le_rfl)⟩
    exact hstep _ (SetTheory.numeral_mem_numeral_of_lt hi) _ _ (ht i hi.le) (ht (i + 1) hi)
  · rintro ⟨m, x, hx, t, rfl, hs, hF⟩
    have hmem := pair_mem_graph t m
    refine ⟨ZFSet.omega, rfl, SetTheory.numeral m, SetTheory.numeral_mem_omega m, graph t m,
      SetTheory.succ (SetTheory.numeral m), rfl, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [← SetTheory.numeral_succ] at hi
      obtain ⟨j, hj, rfl⟩ := SetTheory.mem_numeral.1 hi
      refine ⟨t j, (hmem _ _).2 ⟨j, Nat.le_of_lt_succ hj, rfl, rfl⟩, fun v' hv' => ?_⟩
      obtain ⟨j', -, hjj, rfl⟩ := (hmem _ _).1 hv'
      rw [numeral_eq_numeral.1 hjj]
    · intro v hv
      obtain ⟨j, -, hj, rfl⟩ := (hmem _ _).1 hv
      rw [← SetTheory.numeral_zero, numeral_eq_numeral] at hj
      exact hj ▸ hx
    · intro v hv
      obtain ⟨j, -, hj, rfl⟩ := (hmem _ _).1 hv
      exact numeral_eq_numeral.1 hj ▸ hF
    · intro i hi a b ha hb
      obtain ⟨j, hj, rfl⟩ := SetTheory.mem_numeral.1 hi
      obtain ⟨j₁, -, h₁, rfl⟩ := (hmem _ _).1 ha
      obtain ⟨j₂, -, h₂, rfl⟩ := (hmem _ _).1 hb
      rw [numeral_eq_numeral] at h₁
      rw [← SetTheory.numeral_succ, numeral_eq_numeral] at h₂
      subst h₁ h₂
      exact hs j hj

end Silmaril.Logic.SetTheory.Inductive.Trace.Graph.Proofs
