module

public import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction.Finite

/-! The restriction of simulation to pairs of states in a finite graph is a
finite post-fixed relation. No algorithm for testing simulation is used. -/

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CCL Computational

variable {states : List Term} {s t x y : Term}

private theorem children (n : Node states t) (e : Eval t (.pair x y)) : x ∈ states ∧ y ∈ states := by
  cases n with
  | bot => exact (bot_diverges _ e).elim
  | bit k => cases e.deterministic k
  | pair k hx hy => cases e.deterministic k; exact ⟨hx, hy⟩

private noncomputable def rows (ts : List Term) : List Term := by
  classical
  exact ts.flatMap fun x => (ts.filter fun y => decide (Below x y)).map (.pair x)

private theorem mem_rows {r : Term} :
    r ∈ rows states ↔ ∃ x ∈ states, ∃ y ∈ states, Below x y ∧ Term.pair x y = r := by
  classical
  simp only [rows, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

private theorem advances (closed : Regular states) (s t : Term)
    (hs : s ∈ states) (ht : t ∈ states) (h : Below s t) : Progress false (rows states) (.pair s t) := by
  cases closed s hs with
  | bot => exact .bot (by simp)
  | bit e =>
    obtain ⟨w, k, m⟩ := h.unfold _ e
    cases w with
    | bit => cases m; exact .bit e k
    | pair | lam => exact m.elim
  | pair e hx hy =>
    obtain ⟨w, k, m⟩ := h.unfold _ e
    cases w with
    | bit | lam => exact m.elim
    | pair =>
      obtain ⟨hx', hy'⟩ := children (closed t ht) k
      exact .pair e k (mem_rows.mpr ⟨_, hx, _, hx', m.1, rfl⟩) (mem_rows.mpr ⟨_, hy, _, hy', m.2, rfl⟩)

theorem regular_below (closed : Regular states) (hs : s ∈ states) (ht : t ∈ states) (h : Below s t) :
    Deduces ObjectLaw [] (po s t) := by
  have step : ∀ r ∈ rows states, Progress false (rows states) r := by
    intro r hr
    obtain ⟨x, hx, y, hy, k, rfl⟩ := mem_rows.mp hr
    exact advances closed x y hx hy k
  exact Deduces.mp (Deduces.right (Law.PO_iff s t).object)
    (coinduct_rows step (mem_rows.mpr ⟨s, hs, t, ht, h, rfl⟩))

theorem regular_equal (closed : Regular states) (hs : s ∈ states) (ht : t ∈ states) (h : Equiv s t) :
    Deduces ObjectLaw [] (equal s t) := by
  obtain ⟨l, r⟩ := eq_iff.mp h
  exact Deduces.mp (Deduces.right (Law.eq_iff s t).object)
    (Deduces.conj (regular_below closed hs ht l) (regular_below closed ht hs r))

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction
