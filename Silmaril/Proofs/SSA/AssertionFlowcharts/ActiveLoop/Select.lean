module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Model
public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Path
import Mathlib.Data.Finset.Lattice.Fold

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Nom Ref SepAlg

/-- The clock carries the physical bit in its parity. The names
less than the clock are reserved during selection. -/
def cell (n : ℕ) : Cell := ⟨decide (n % 2 = 1)⟩

private theorem advance (n : ℕ) (w : Cell) (s : Finset ℕ) :
    ∃ k, cell (n + k + 1) = w ∧ s ⊆ Finset.range (n + k + 1) := by
  let m := s.sup id
  have bound {a} (h : a ∈ s) : a ≤ m := Finset.le_sup (f := id) h
  obtain ⟨b⟩ := w
  cases b
  · refine ⟨n + 2*m + 1, ?_, fun a h => Finset.mem_range.mpr (by have := bound h; omega)⟩
    simp [cell, show (n + (n + 2*m + 1) + 1) % 2 = 0 by omega]
  · refine ⟨n + 2*m, ?_, fun a h => Finset.mem_range.mpr (by have := bound h; omega)⟩
    simp [cell, show (n + (n + 2*m) + 1) % 2 = 1 by omega]

variable {S : ActSig} [∀ k, Nominal ℕ (S.Ret k)]
    (M : Machine ℕ S Cell) {X : Type} [Nominal ℕ X]

def legal (a : S.Act) (n : ℕ) (v : S.R a × ℕ) : Prop :=
  ∃ O B, M.step a (cell n) = some O ∧ Res.mk B (v.1, cell (n + v.2 + 1)) ∈ O ∧
    B ⊆ supp (v.1, cell (n + v.2 + 1)) ∧ Disjoint B (Finset.range n) ∧
    supp (v.1, cell (n + v.2 + 1)) ⊆ Finset.range (n + v.2 + 1)

open Classical in
noncomputable def select : Selector S.R :=
  fun a n => if h : ∃ v, legal M a n v then some h.choose else none

variable {M} {a : S.Act} {κ : S.R a → Tree S.R X} {n k : ℕ} {b : S.R a}

theorem selected {O} (he : M.step a (cell n) = some O) (hne : O.Nonempty) :
    ∃ v, select M a n = some v := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨B, ⟨x, w⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (Finset.range n)
  obtain ⟨k, hw, hk⟩ := advance n w (supp (x, w))
  have h : ∃ v, legal M a n v := by
    refine ⟨(x, k), O, B ∩ supp (x, w), he, ?_⟩
    rw [hw, Res.mk_inter_supp]
    exact ⟨ho, Finset.inter_subset_right, hd.mono_left Finset.inter_subset_left, hk⟩
  exact ⟨h.choose, by simp only [select, dite_eq_left h]⟩

private theorem chosen (h : select M a n = some (b, k)) : legal M a n (b, k) := by
  unfold select at h
  split at h
  · rename_i ex
    exact Option.some.inj h ▸ ex.choose_spec
  · cases h

variable [∀ k, Nominal ℕ (S.Arg k)]

theorem chosen_step (hc : Supports (↑(Finset.range n) : Set ℕ) (Tree.node a κ))
    (h : select M a n = some (b, k)) :
    ∃ B, Disjoint B (Finset.range n) ∧ B ⊆ Finset.range (n + k + 1) ∧
      M.Step (.node a κ) (cell n) B (κ b) (cell (n + k + 1)) ∧
      Supports (↑(Finset.range (n + k + 1)) : Set ℕ) (κ b) := by
  obtain ⟨O, B, he, hb, hs, hd, hk⟩ := chosen h
  have q : M.StepN (.node a κ) (cell n) B (supp (b, cell (n + k + 1))) (κ b) (cell (n + k + 1)) :=
    ⟨a, κ, O, b, rfl, he, hb, hs, ⟨_, hc, hd⟩, by simp [supp_cell], rfl, rfl⟩
  refine ⟨B, hd, hs.trans hk, q.step, fun π hh => q.supports hc π (fun x hx => hh x ?_)⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.range_mono (by omega) hx
  · exact hk hx

variable {c : Tree S.R X} {j : ℕ} {x : X}

theorem exits (hc : Supports (↑(Finset.range n) : Set ℕ) c) (h : Path (select M) c n (some x) j) :
    ∃ B, Disjoint B (Finset.range n) ∧ B ⊆ Finset.range j ∧ M.Exits c (cell n) B x (cell j) := by
  generalize he : some x = z at h
  induction h with
  | ret => obtain rfl := Option.some.inj he; exact ⟨∅, by simp, by simp, .ret ..⟩
  | bot => cases he
  | node sel h ih =>
    obtain ⟨B, hd, hb, s, hs⟩ := chosen_step hc sel
    obtain ⟨A, ha, hj, r⟩ := ih hs he
    refine ⟨B ∪ A, Finset.disjoint_union_left.mpr ⟨hd, ?_⟩, ?_, .step s r⟩
    · exact ha.mono_right (Finset.range_mono (by omega))
    · exact Finset.union_subset (hb.trans (Finset.range_mono (mono h))) hj

private theorem last {c d e : Tree S.R X} {u v w B}
    (h : M.Reaches c u d v) (q : M.Step d v B e w) : M.Reaches c u e w := by
  induction h with
  | refl => exact .step q (.refl ..)
  | step h _ ih => exact .step h (ih q)

/-- A safe, total tree has a selected finite exit. Otherwise the
configurations with no selected exit witness coinductive divergence. -/
theorem total (hc : Supports (↑(Finset.range n) : Set ℕ) c)
    (nf : ¬ M.Faults c (cell n)) (nd : ¬ M.Diverges c (cell n)) (nb : ¬ M.Blocked c (cell n)) :
    ∃ x j, Path (select M) c n (some x) j := by
  by_contra ne
  let D := fun (t : Tree S.R X) w => ∃ i, w = cell i ∧
    Supports (↑(Finset.range i) : Set ℕ) t ∧ M.Reaches c (cell n) t w ∧
    ¬ ∃ x j, Path (select M) t i (some x) j
  apply nd
  refine ⟨D, ⟨n, rfl, hc, .refl .., ne⟩, ?_⟩
  rintro t w ⟨i, rfl, ht, r, no⟩
  rcases t.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl rfl
  · exact (no ⟨x, i, .ret ..⟩).elim
  · cases he : M.step a (cell i) with
    | none => exact (nf ⟨_, _, _, _, r, rfl, he⟩).elim
    | some O =>
      have ne : O ≠ ∅ := fun h => nb ⟨_, _, _, _, r, rfl, he.trans (congrArg some h)⟩
      obtain ⟨⟨b, k⟩, sel⟩ := selected he (Set.nonempty_iff_ne_empty.mpr ne)
      obtain ⟨B, _, _, s, hs⟩ := chosen_step ht sel
      exact .inr ⟨B, _, _, s, i + k + 1, rfl, hs, last r s,
        fun ⟨x, j, q⟩ => no ⟨x, j, .node sel q⟩⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
