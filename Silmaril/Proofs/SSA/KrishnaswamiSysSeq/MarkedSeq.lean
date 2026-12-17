module

public import Silmaril.SSA.KrishnaswamiSysSeq.MarkedSeq.Defs

/-! Silmaril proofs for the indexed observations of a single marked run. -/

public section

namespace SSA.Sys.Proofs

variable {St : Type*} {S : Sys St} {s : St}

theorem near_iff_markedSeq (n : ℕ) :
    S.Near n s ↔ ∃ r : S.MarkedSeq s, r.marked n := by
  induction n generalizing s with
  | zero =>
    constructor
    · rintro ⟨t, hm, hi⟩
      obtain ⟨f, h0, ht, hc⟩ := hi.exists_seq
      let r : S.MarkedSeq t := ⟨f, h0, ht, hc⟩
      refine ⟨r.cons (Or.inr ⟨true, hm⟩), ?_⟩
      change S.move s true (f 0)
      rwa [h0]
    · rintro ⟨r, hm⟩
      change S.move (r.state 0) true (r.state 1) at hm
      rw [r.start] at hm
      exact ⟨r.state 1, hm, Sys.Inf.of_seq r.tr r.cofinal 1⟩
  | succ n ih =>
    constructor
    · rintro ⟨t, ht, hn⟩
      obtain ⟨r, hm⟩ := ih.mp hn
      exact ⟨r.cons ht, hm⟩
    · rintro ⟨r, hm⟩
      have ht := r.tr 0
      rw [r.start] at ht
      refine ⟨r.state 1, ht, ih.mpr ⟨r.drop 1, ?_⟩⟩
      change r.marked (1 + n)
      rwa [Nat.add_comm]

variable {St' : Type*} {V : Sys St'} {R : St → St' → Prop} {v : St'}

theorem lift_markedSeq (h : Sim S V R) (hR : R s v) (r : S.MarkedSeq s) :
    ∃ q : V.MarkedSeq v, (∀ i, R (r.state i) (q.state i)) ∧
      ∀ i, r.marked i → q.marked i := by
  classical
  let X (i : ℕ) := {y : St' // R (r.state i) y}
  -- For an ambiguous edge, lift a marked move whenever one is available.
  have can : ∀ i (y : X i), ∃ z : X (i + 1),
      V.tr y.val z.val ∧ (r.marked i → V.move y.val true z.val) := by
    intro i y
    by_cases hm : r.marked i
    · obtain ⟨b, z, hz, hb, hr⟩ := h.move _ _ true _ y.property hm
      rw [hb rfl] at hz
      exact ⟨⟨z, hr⟩, Or.inr ⟨true, hz⟩, fun _ => hz⟩
    · obtain ⟨z, hz, hr⟩ := h.tr y.property (r.tr i)
      exact ⟨⟨z, hr⟩, hz, fun hi => (hm hi).elim⟩
  let g : (i : ℕ) → X i :=
    Nat.rec ⟨v, by rwa [r.start]⟩ fun i y => (can i y).choose
  have edge (i : ℕ) : V.tr (g i).val (g (i + 1)).val ∧
      (r.marked i → V.move (g i).val true (g (i + 1)).val) :=
    (can i (g i)).choose_spec
  let q : V.MarkedSeq v := {
    state := fun i => (g i).val
    start := rfl
    tr := fun i => (edge i).1
    cofinal := fun i => by
      obtain ⟨j, hij, hm⟩ := r.cofinal i
      exact ⟨j, hij, (edge j).2 hm⟩
  }
  exact ⟨q, fun i => (g i).property, fun i => (edge i).2⟩

end SSA.Sys.Proofs
