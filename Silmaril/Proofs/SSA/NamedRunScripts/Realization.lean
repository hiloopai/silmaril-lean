module

public import Silmaril.SSA.NamedRunScripts.Names.Thms

/-! When a projected word or stream admits a named environment for (T1). -/

public section

namespace SSA.NamedRunScripts.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : ℕ → E.Q}

/-- The observer can be used with any finite set of names known to the scheduler. -/
theorem named_at (h : Visible w D) (H : Finset A) : (observer w D).Named H := by
  have n := named h
  exact ⟨fun π _ => n.part π (by simp), fun π _ => n.move π (by simp), n.known,
    fun s x B N l b y _ => n.made s x B N l b y (Finset.empty_subset s), n.fresh⟩

/-- Local support certificates suffice even when the sets shrink between moves. -/
theorem Exposure.visible {K : ℕ → Finset A} (h : Exposure w D K)
    (down : ∀ i, w.active (i+1) → w.active i) : Visible w D := by
  have bound : ∀ i, w.active i → K i ⊆ w.seen D i := by
    intro i
    induction i with
    | zero => exact fun _ => h.start
    | succ i ih =>
      intro hi
      exact (h.next i (down i hi)).trans
        (Finset.union_subset_union_left (Finset.union_subset_union_left (ih (down i hi))))
  have sub (i) (hi : w.active i) :
      K i ∪ (w.line i).made ∪ (w.line i).label.given ⊆ w.seen D (i+1) :=
    Finset.union_subset_union_left (Finset.union_subset_union_left (bound i hi))
  exact ⟨supports_mono h.start h.initial, h.known, h.fresh,
    fun i hi => supports_mono ((h.next i hi).trans (sub i hi)) (h.part i hi),
    fun i hi => supports_mono (sub i hi) (h.label i hi)⟩

/-- Literal positions realize the script with no permanent environment names. -/
theorem realizes (h : Visible w D) : Realizes w D (observer w D) (w.atPos D) := by
  exact ⟨named_at h D, supports_at (i := 0) h.initial, rfl, fun _ _ => rfl,
    fun _ hi => ⟨true, Read.literal trivial hi⟩⟩

/-- Necessity holds for arbitrary hidden state and arbitrary marks.
Only made and given names can increase support. -/
theorem Realizes.visible (r : Realizes w D E q)
    (down : ∀ i, w.active (i+1) → w.active i) : Visible w D := by
  have sub (i) : D ⊆ w.seen D i := w.seen_mono D (Nat.zero_le i)
  have project (i) (hs : Supports (↑(w.seen D i) : Set A) (q i)) :
      Supports (↑(w.seen D i) : Set A) (E.part (q i)) := by
    intro π fix
    rw [← r.named.part π (fun a ha => fix a (sub i ha)), hs π fix]
  have next : ∀ i, w.active i →
      Supports (↑(w.seen D (i+1)) : Set A) (q (i+1)) ∧
      Supports (↑(w.seen D (i+1)) : Set A) (w.line i).label := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨b, m⟩ := r.move 0 hi
      exact r.named.made _ _ _ _ _ b _ (sub 0) r.start m
    | succ i ih =>
      intro hi
      obtain ⟨b, m⟩ := r.move (i+1) hi
      exact r.named.made _ _ _ _ _ b _ (sub (i+1)) (ih (down i hi)).1 m
  refine ⟨r.initial ▸ project 0 r.start, ?_, ?_, ?_, fun i hi => (next i hi).2⟩
  · intro i hi
    obtain ⟨_, m⟩ := r.move i hi
    exact r.named.known _ _ _ _ _ _ m
  · intro i hi
    obtain ⟨_, m⟩ := r.move i hi
    exact r.named.fresh _ _ _ _ _ _ m
  · intro i hi
    rw [← r.part i hi]
    exact project (i+1) (next i hi).1

/-- Exact criterion for a finite word (including the empty word) or a stream.
The realization may have any state space with a permutation action. -/
theorem realizable_iff (down : ∀ i, w.active (i+1) → w.active i) :
    (∃ (env : Pool.Env A W F X) (_ : MulAction (FinPerm A) env.Q) (states : ℕ → env.Q),
      Realizes w D env states) ↔ Visible w D := by
  constructor
  · rintro ⟨_, _, _, r⟩
    exact Realizes.visible r down
  · exact fun h => ⟨observer w D, inferInstance, w.atPos D, realizes h⟩

end SSA.NamedRunScripts.Proofs
