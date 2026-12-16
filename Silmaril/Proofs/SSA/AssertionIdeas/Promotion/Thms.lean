module

public import Silmaril.SSA.AssertionIdeas.Promotion.Defs

/-! # Eliminate a nonescaping cell across arbitrary back edges and strictly local calls -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Promotion

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Promotion
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

variable {L V X Y : Type} {I : Post (Heap L V) (X × V)} {Q : Post (Heap L V) Y}
  {b : Block L V X Y} {w : V} {h : Heap L V} {body : X → Block L V X Y}

theorem checked_step (ok : Checked I Q b w h) : h ∈ raw (promoted b w) (Sum.elim Q I) := by
  induction ok with
  | exit m | jump m => simpa only [promoted, raw_ret, Sum.elim_inl, Sum.elim_inr] using m
  | read _ ih | write _ ih => exact ih
  | call ex _ ih =>
    rw [promoted, raw_seq]
    exact wp_subset_raw _ _ (exact_triple ex (by rintro _ rfl z g hz; exact ih z g hz) rfl)

variable [DecidableEq L] [Infinite L]

/-- The reverse implication needs success for cofinitely many choices.
Each finite prefix can exclude a further finite set of used locations. -/
private structure Tracks (h : Heap L V) (src : L → Prop) (dst : Prop) : Prop where
  forward : dst → ∀ a, h.get a = none → src a
  backward : ∀ B : Set L, B.Finite → (∀ a, a ∉ B → h.get a = none → src a) → dst

omit [DecidableEq L] in
private theorem Tracks.const {p : L → Prop} {q : Prop} (eq : ∀ a, h.get a = none → (p a ↔ q)) :
    Tracks h p q := by
  refine ⟨fun v a fresh => (eq a fresh).mpr v, fun B finite all => ?_⟩
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (finite.union h.finite).toFinset
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ha
  exact (eq a ha.2).mp (all a ha.1 ha.2)

omit [DecidableEq L] [Infinite L] in
private theorem Tracks.change {p p' : L → Prop} {q q' : Prop} (tr : Tracks h p q)
    (e : ∀ a, h.get a = none → (p' a ↔ p a)) (d : q' ↔ q) : Tracks h p' q' :=
  ⟨fun v a fr => (e a fr).mpr (tr.forward (d.mp v) a fr),
   fun B hb all => d.mpr (tr.backward B hb fun a na fr => (e a fr).mp (all a na fr))⟩

omit [Infinite L] in
private theorem call_wp {Z : Type} {f : Beh (Heap L V) Z} (ex : Exact {h} f)
    {a : L} (fr : h.get a = none) (v : V) (R : Z × Heap L V → Prop) :
    Catastrophic.wp R (f (h.put a (some v))) ↔
      ∀ z g, Out f h z g → g.get a = none → R (z, g.put a (some v)) := by
  have j : Join h (Heap.cell a v) (h.put a (some v)) :=
    join_comm (Heap.union_cell.mpr ⟨fr, rfl⟩)
  rw [ex h rfl _ _ j]
  constructor
  · exact fun test z g out fresh => test z g out _ (join_comm (Heap.union_cell.mpr ⟨fresh, rfl⟩))
  · intro test z g out whole split
    obtain ⟨fresh, rfl⟩ := Heap.union_cell.mp (join_comm split)
    exact test z g out fresh

private theorem block_tracks (ok : Checked I Q b w h)
    (R : L → (Y ⊕ X) × Heap L V → Prop) (T : (Y ⊕ (X × V)) × Heap L V → Prop)
    (done : ∀ a y g, R a (.inl y, g) ↔ T (.inl y, g))
    (jump : ∀ x v g, g ∈ I (x, v) →
      Tracks g (fun a => R a (.inr x, g.put a (some v))) (T (.inr (x, v), g))) :
    Tracks h (fun a => Catastrophic.wp (R a) (memory a b (h.put a (some w))))
      (Catastrophic.wp T (promoted b w h)) := by
  induction ok with
  | @exit y w h _ =>
    apply Tracks.const
    intro a fr
    have restore : h.put a none = h := fr ▸ Heap.put_get h a
    simp [memory, promoted, seq, ret, Heap.free, Heap.get_put, Heap.put_put, restore, done]
  | jump m =>
    simpa only [memory, promoted, ret, Catastrophic.wp_pure] using jump _ _ _ m
  | read _ ih =>
    apply ih.change _ Iff.rfl
    intro a _
    rw [memory, Heap.read_known (Heap.get_put ..)]
  | write _ ih =>
    apply ih.change _ Iff.rfl
    intro a _
    simp [memory, seq, Heap.write, Heap.get_put, Heap.put_put]
  | @call Z f k w h ex _ ih =>
    simp only [memory, promoted, seq, Catastrophic.wp_bind]
    constructor
    · intro ht a fr
      apply (call_wp ex fr w _).mpr
      intro z g out fresh
      exact (ih z g out).forward (((Catastrophic.wp_iff _).mp ht).2 (z, g) out) a fresh
    · intro B hb all
      have safe := (exact_iff ..).mp ex h rfl emp h (join_emp h)
      refine (Catastrophic.wp_iff _).mpr ⟨by rw [safe]; exact WithTop.coe_ne_top, ?_⟩
      rintro ⟨z, g⟩ out
      refine (ih z g out).backward (B ∪ {a | h.get a ≠ none}) (hb.union h.finite) ?_
      intro a na fresh
      have fr : h.get a = none := not_not.mp (fun m => na (.inr m))
      exact (call_wp ex fr w _).mp (all a (fun m => na (.inl m)) fr) z g out fresh

private theorem stages (ok : ∀ x v g, g ∈ I (x, v) → Checked I Q (body x) v g)
    (R : Y × Heap L V → Prop) (n : Nat) (x : X) (hh : h ∈ I (x, w)) :
    Tracks h (fun a => Catastrophic.wp R (approx (fun t => memory a (body t)) n x (h.put a (some w))))
      (Catastrophic.wp R (approx (fun t : X × V => promoted (body t.1) t.2) n (x, w) h)) := by
  induction n generalizing x w h with
  | zero => exact Tracks.const (fun _ _ => Iff.rfl)
  | succ n ih =>
    simp only [approx, seq, Catastrophic.wp_bind]
    apply block_tracks (ok x w h hh)
    · exact fun _ _ _ => Iff.rfl
    · exact fun x v g m => ih x m

/-- Equality includes safety and the same final heap, result and exit.
No disjointness from *future* allocations is assumed. -/
theorem promote (ok : ∀ x v g, g ∈ I (x, v) → Checked I Q (body x) v g) (x : X) (w : V) :
    Equation (I (x, w)) (allocated body x w) (parameterized body (x, w)) Q := by
  have safe : I (x, w) ⊆ raw (parameterized body (x, w)) Q :=
    InductiveAt.sound (fun z _ m => checked_step (ok z.1 z.2 _ m)) (x, w)
  have same : Set.EqOn (allocated body x w) (parameterized body (x, w)) (I (x, w)) := by
    intro h hh
    apply wp_ext
    intro R
    simp only [allocated, seq, Catastrophic.wp_bind, Heap.wp_alloc, parameterized, dagger, wp_iSup]
    exact ⟨fun all n => (stages ok R n x hh).backward ∅ Set.finite_empty fun a _ fr => all a fr n,
      fun all a fr n => (stages ok R n x hh).forward (all n) a fr⟩
  exact ⟨fun h hh => by simpa only [raw, Set.mem_ofPred_eq, same hh] using safe hh, safe, same⟩

end Silmaril.Proofs.SSA.AssertionIdeas.Promotion
