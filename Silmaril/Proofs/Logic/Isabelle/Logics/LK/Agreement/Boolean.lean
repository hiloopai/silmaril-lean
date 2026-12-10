module

public import Silmaril.Logic.Isabelle.Logics.LK.Agreement.Defs

/-! Finite case splitting in the existing classical natural-deduction calculus. -/

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK.Agreement

open Silmaril.Logic.Isabelle.Logics
open Silmaril.Logic.Isabelle.Logics.LK.Agreement
open Silmaril.Logic.Institution.Examples
open Silmaril.Consequence (DerivationSystem)

private abbrev system := Silmaril.Consequence.FirstOrder.ND.system LK0.signature

private theorem infer (r : Silmaril.Consequence.FirstOrder.ND.Rule LK0.signature 0)
    (hs : r.side = true) (hp : ∀ j ∈ r.prems, system.derives [] j) :
    system.derives [] r.concl := by
  obtain ⟨ts, ht, he⟩ := DerivationSystem.exists_trees hp
  exact ⟨.infer ⟨0, r⟩ _ ts, .infer ⟨hs, he.symm, rfl⟩ ht, rfl⟩

variable {g d : List Sentence} {a b p : Sentence}

private theorem hyp (h : a ∈ g) : ND g a :=
  infer (.hyp g a) (decide_eq_true h) (fun _ hm => (List.not_mem_nil hm).elim)

private theorem weak (w : g ⊆ d) (h : ND g a) : ND d a :=
  infer (.weaken g d a) (decide_eq_true w) (List.forall_mem_singleton.mpr h)

private theorem negI (h : ND (a :: g) b) (hn : ND (a :: g) (.not b)) : ND g (.not a) :=
  infer (.notIntro g a b) rfl (List.forall_mem_cons.mpr ⟨h, List.forall_mem_singleton.mpr hn⟩)

private theorem absurd (h : ND g a) (hn : ND g (.not a)) : ND g p :=
  infer (.notElim g a p) rfl (List.forall_mem_cons.mpr ⟨h, List.forall_mem_singleton.mpr hn⟩)

private theorem split (h : ND (a :: g) p) (hn : ND (.not a :: g) p) : ND g p := by
  have no : ND (.not p :: g) (.not a) :=
    negI (weak (by grind) h) (hyp (by simp))
  have yes : ND (.not p :: g) (.not (.not a)) :=
    negI (weak (by grind) hn) (hyp (by simp))
  exact infer (.dne g p) rfl (List.forall_mem_singleton.mpr (negI no yes))

private def atoms : {k : ℕ} → UFOL.Formula LK0.signature k → List ℕ
  | _, .rel i _ => [i]
  | _, .not a => atoms a
  | _, .and a b => atoms a ++ atoms b
  | _, _ => []

private def settled (d : List Sentence) (i : ℕ) : Prop := atom i ∈ d ∨ .not (atom i) ∈ d

/-- Extend a non-proving context with literals while avoiding the same goal. -/
private theorem extend (ls : List ℕ) (hn : ¬ ND g p) :
    ∃ d, g ⊆ d ∧ ¬ ND d p ∧ ∀ i ∈ ls, settled d i := by
  induction ls generalizing g with
  | nil => exact ⟨g, by simp, hn, by simp⟩
  | cons i ls ih =>
    by_cases h : ND (atom i :: g) p
    · obtain ⟨d, hd, hn, hs⟩ := ih (fun h' => hn (split h h'))
      exact ⟨d, fun _ hm => hd (.tail _ hm), hn,
        List.forall_mem_cons.mpr ⟨.inr (hd (.head _)), hs⟩⟩
    · obtain ⟨d, hd, hn, hs⟩ := ih h
      exact ⟨d, fun _ hm => hd (.tail _ hm), hn,
        List.forall_mem_cons.mpr ⟨.inl (hd (.head _)), hs⟩⟩

private def model (d : List Sentence) : LK0.Model :=
  ⟨Unit, ⟨()⟩, fun _ _ => (), fun i _ => atom i ∈ d⟩

private theorem truth (hp : Propositional p) (hh : ∀ i ∈ atoms p, settled d i) :
    (UFOL.Sentence.Holds (model d) p → ND d p) ∧
    (¬ UFOL.Sentence.Holds (model d) p → ND d (.not p)) := by
  induction hp with
  | atom i =>
    exact ⟨fun h => hyp h, fun h => hyp ((hh i (.head _)).resolve_left h)⟩
  | tt =>
    exact ⟨fun _ => infer (.ttIntro d) rfl (fun _ hm => (List.not_mem_nil hm).elim),
      fun h => (h trivial).elim⟩
  | @not a _ ih =>
    obtain ⟨ha, hn⟩ := ih hh
    exact ⟨hn, fun h => negI (weak (by simp) (ha (Classical.byContradiction h))) (hyp (.head _))⟩
  | @and a b _ _ ia ib =>
    obtain ⟨ha, hna⟩ := ia (fun i h => hh i (List.mem_append_left _ h))
    obtain ⟨hb, hnb⟩ := ib (fun i h => hh i (List.mem_append_right _ h))
    constructor
    · intro h
      exact infer (.andIntro d a b) rfl
        (List.forall_mem_cons.mpr ⟨ha h.1, List.forall_mem_singleton.mpr (hb h.2)⟩)
    · intro h
      have hc : ND (.and a b :: d) (.and a b) := hyp (.head _)
      by_cases hv : UFOL.Sentence.Holds (model d) a
      · exact negI (infer (.andRight _ a b) rfl (List.forall_mem_singleton.mpr hc))
          (weak (by simp) (hnb (fun hw => h ⟨hv, hw⟩)))
      · exact negI (infer (.andLeft _ a b) rfl (List.forall_mem_singleton.mpr hc))
          (weak (by simp) (hna hv))

theorem countermodel (hg : ∀ a ∈ g, Propositional a) (hp : Propositional p) (hn : ¬ ND g p) :
    ∃ m, ¬ LK.sat m (translated g p) := by
  obtain ⟨d, hd, hn, hs⟩ := extend ((p :: g).flatMap atoms) hn
  have settledAt (q : Sentence) (hq : q ∈ p :: g) : ∀ i ∈ atoms q, settled d i :=
    fun i hi => hs i (List.mem_flatMap.mpr ⟨q, hq, hi⟩)
  refine ⟨model d, fun h => hn ((truth hp (settledAt p (.head _))).1 ?_)⟩
  apply (LK0.Native.validIn (model d) ⟨0, g, p⟩).mp h Fin.elim0
  intro a ha
  by_contra hc
  exact hn (absurd (hyp (hd ha)) ((truth (hg a ha) (settledAt a (.tail _ ha))).2 hc))

end Silmaril.Proofs.Logic.Isabelle.Logics.LK.Agreement
