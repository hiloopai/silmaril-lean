module

public import Silmaril.Logic.Smt.Euf.Finite.Defs
import Silmaril.Logic.Smt.Euf.Thms
import Silmaril.Proofs.Logic.Smt.Euf.Finite.Complete
import Mathlib.Data.Finset.Card

public section

namespace Silmaril.Proofs.Logic.Smt.Euf.Finite

open Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Euf
open Silmaril.Logic.Smt.Euf.Finite
open Silmaril.Logic.Egg

variable {U : Type} {A : Uflia.Signature U}

private def Explained (p : Problem A) (a b : Node A) : Prop :=
  ∃ h : a.1 = b.1, Closure p.equalities (h ▸ a.2) b.2

private theorem explained_symm {p : Problem A} {a b : Node A}
    (h : Explained p a b) : Explained p b a := by
  obtain ⟨s, a⟩ := a
  obtain ⟨t, b⟩ := b
  obtain ⟨e, h⟩ := h
  cases e
  exact ⟨rfl, .symm h⟩

private theorem explained_trans {p : Problem A} {a b c : Node A}
    (hab : Explained p a b) (hbc : Explained p b c) : Explained p a c := by
  obtain ⟨s, a⟩ := a
  obtain ⟨t, b⟩ := b
  obtain ⟨u, c⟩ := c
  obtain ⟨e, h⟩ := hab
  obtain ⟨f, hf⟩ := hbc
  cases e
  cases f
  exact ⟨rfl, .trans h hf⟩

section
variable [DecidableEq U]

private theorem explained_of_congruent {p : Problem A} {ops : OpMatch A}
    {related : Node A → Node A → Bool}
    (sound : ∀ {a b}, related a b = true → Explained p a b) :
    ∀ {a b}, congruent ops related a b = true → Explained p a b
  | ⟨s, .app (n := n) (w := w) op args⟩, ⟨t, .app (n := k) (w := v) op' args'⟩, h => by
    by_cases hn : n = k
    · subst k
      by_cases hw : w = v
      · subst v
        by_cases hs : s = t
        · subst t
          have checks : ((ops op op').isSome &&
              (List.finRange n).all (fun i => related ⟨w i, args i⟩ ⟨w i, args' i⟩)) = true := by
            simpa only [congruent, eq_self, dite_true] using h
          obtain ⟨hop, hargs⟩ := Bool.and_eq_true_iff.mp checks
          have eq := eq_of_heq ((ops op op').get hop).down
          subst op'
          refine ⟨rfl, .congr op args args' fun i => ?_⟩
          obtain ⟨_, hi⟩ := sound (List.all_eq_true.mp hargs i (List.mem_finRange i))
          exact hi
        · simp [congruent, hs] at h
      · simp [congruent, hw] at h
    · simp [congruent, hn] at h
  | ⟨_, .var i⟩, _, _ => i.elim0
  | _, ⟨_, .var i⟩, _ => i.elim0

private theorem congruent_of_same_op {ops : OpMatch A} (self : MatchesSelf ops)
    {related : Node A → Node A → Bool} {n : Nat} {w : Fin n → Uflia.SortCode U}
    {s : Uflia.SortCode U} (op : A.operations n w s) (a b : ∀ i, Term A (w i))
    (h : ∀ i, related ⟨w i, a i⟩ ⟨w i, b i⟩ = true) :
    congruent ops related ⟨s, .app op a⟩ ⟨s, .app op b⟩ = true := by
  simp only [congruent, eq_self, dite_true, self op, Bool.true_and, List.all_eq_true]
  exact fun i _ => h i

variable [DecidableEq (Node A)]

private theorem round_extends (ops : OpMatch A) (nodes : Finset (Node A))
    (premises r : Table A) : r ⊆ round ops nodes premises r :=
  Finset.subset_union_left

private theorem round_bounded {ops : OpMatch A} {nodes : Finset (Node A)}
    {premises r : Table A} (hr : r ⊆ nodes ×ˢ nodes) :
    round ops nodes premises r ⊆ nodes ×ˢ nodes :=
  Finset.union_subset hr (Finset.filter_subset _ _)

private theorem round_sound {ops : OpMatch A} {nodes : Finset (Node A)}
    {p : Problem A} {r : Table A} (hr : ∀ a b, (a, b) ∈ r → Explained p a b) :
    ∀ a b, (a, b) ∈ round ops nodes (p.equalities.map endpoints).toFinset r → Explained p a b := by
  intro a b h
  rcases Finset.mem_union.mp h with h | step
  · exact hr a b h
  have enabled := (Finset.mem_filter.mp step).2
  rcases enabled with rfl | assumed | reverse | ⟨c, _, ac, cb⟩ | apps
  · exact ⟨rfl, .refl a.2⟩
  · obtain ⟨e, he, hp⟩ := List.mem_map.mp (List.mem_toFinset.mp assumed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨rfl, closure_assume he⟩
  · exact explained_symm (hr _ _ reverse)
  · exact explained_trans (hr _ _ ac) (hr _ _ cb)
  · exact explained_of_congruent (fun h => hr _ _ (of_decide_eq_true h)) apps

private theorem saturate_sound (ops : OpMatch A) (nodes : Finset (Node A)) (p : Problem A) :
    ∀ fuel (r : Table A), (∀ a b, (a, b) ∈ r → Explained p a b) →
    ∀ a b, (a, b) ∈ saturateFrom ops nodes (p.equalities.map endpoints).toFinset fuel r →
      Explained p a b := by
  intro fuel
  induction fuel with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    intro r hr
    by_cases stable : round ops nodes (p.equalities.map endpoints).toFinset r ⊆ r
    · simpa only [saturateFrom, ite_eq_left stable] using hr
    · simpa only [saturateFrom, ite_eq_right stable] using
        ih _ (round_sound (ops := ops) (nodes := nodes) hr)

private theorem card_grows {ops : OpMatch A} {nodes : Finset (Node A)}
    {premises r : Table A} (hn : ¬ round ops nodes premises r ⊆ r) :
    r.card < (round ops nodes premises r).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨round_extends ops nodes premises r, fun e => hn (e ▸ Finset.Subset.refl _)⟩)

private theorem saturate_fixed (ops : OpMatch A) (nodes : Finset (Node A)) (premises : Table A) :
    ∀ fuel (r : Table A), r ⊆ nodes ×ˢ nodes → (nodes ×ˢ nodes).card ≤ fuel + r.card →
    let result := saturateFrom ops nodes premises fuel r
    result ⊆ nodes ×ˢ nodes ∧ round ops nodes premises result ⊆ result := by
  intro fuel
  induction fuel with
  | zero =>
    intro r bounded available
    refine ⟨bounded, ?_⟩
    change round ops nodes premises r ⊆ r
    by_contra strict
    have grow := card_grows strict
    have upper := Finset.card_le_card (round_bounded bounded (ops := ops) (premises := premises))
    omega
  | succ fuel ih =>
    intro r bounded available
    by_cases stable : round ops nodes premises r ⊆ r
    · simpa only [saturateFrom, ite_eq_left stable] using And.intro bounded stable
    · have grow := card_grows stable
      simpa only [saturateFrom, ite_eq_right stable] using
        ih _ (round_bounded bounded (ops := ops) (premises := premises)) (by omega)

private theorem table_bounds (ops : OpMatch A) (p : Problem A) :
    let nodes := (support p).toFinset
    table ops p ⊆ nodes ×ˢ nodes ∧
      round ops nodes (p.equalities.map endpoints).toFinset (table ops p) ⊆ table ops p :=
  saturate_fixed ops _ _ _ ∅ (Finset.empty_subset _) (by simp)

theorem table_fixed (ops : OpMatch A) (p : Problem A) :
    round ops (support p).toFinset (p.equalities.map endpoints).toFinset (table ops p) =
      table ops p :=
  Finset.Subset.antisymm (table_bounds ops p).2 (round_extends ops _ _ _)

private theorem table_closed (ops : OpMatch A) (self : MatchesSelf ops) (p : Problem A) :
    Closed p fun a b => (a, b) ∈ table ops p := by
  let nodes := (support p).toFinset
  let premises := (p.equalities.map endpoints).toFinset
  let r := table ops p
  have fixed : r ⊆ nodes ×ˢ nodes ∧ round ops nodes premises r ⊆ r :=
    table_bounds ops p
  have add {a b : Node A} (ha : a ∈ nodes) (hb : b ∈ nodes)
      (h : Enabled ops nodes premises r a b) : (a, b) ∈ r :=
    fixed.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h⟩))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hm := List.mem_toFinset.mpr ha
    exact add hm hm (Or.inl rfl)
  · intro a b h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (fixed.1 h)
    exact add hb ha (Or.inr (Or.inr (Or.inl h)))
  · intro a b c hab hbc
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (fixed.1 hab)
    obtain ⟨_, hc⟩ := Finset.mem_product.mp (fixed.1 hbc)
    exact add ha hc (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, hab, hbc⟩))))
  · intro e he
    have h := endpoints_mem (List.mem_append_left p.disequalities he)
    exact add (List.mem_toFinset.mpr h.1) (List.mem_toFinset.mpr h.2)
      (Or.inr (Or.inl (List.mem_toFinset.mpr (List.mem_map_of_mem he))))
  · intro n w s op a b ha hb h
    exact add (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      (Or.inr (Or.inr (Or.inr (Or.inr
        (congruent_of_same_op self op a b (fun i => decide_eq_true (h i)))))))

theorem mem_table_iff (ops : OpMatch A) (self : MatchesSelf ops) (p : Problem A)
    {s : Uflia.SortCode U} {a b : Term A s}
    (ha : (⟨s, a⟩ : Node A) ∈ support p) (hb : (⟨s, b⟩ : Node A) ∈ support p) :
    (⟨s, a⟩, ⟨s, b⟩) ∈ table ops p ↔ Closure p.equalities a b := by
  refine ⟨?_, related_of_closure (table_closed ops self p) ha hb⟩
  intro h
  obtain ⟨_, proof⟩ := saturate_sound ops (support p).toFinset p _ ∅
    (fun _ _ hmem => (Finset.notMem_empty _ hmem).elim) _ _ h
  exact proof

end

end Silmaril.Proofs.Logic.Smt.Euf.Finite
