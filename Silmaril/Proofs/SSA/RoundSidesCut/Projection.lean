module

public import Silmaril.SSA.RoundSidesCut.Defs

/-! Forget the extra fields of the independent symmetric invariant to
obtain Neel Krishnaswami's T0 at the very same state. -/

public section

namespace SSA.Pool.RoundSides.Cut.Proofs

open Nom
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {D D₀ ids : Finset A} {m : Sides A} {s t : State S E} {es : List (Event A W F X × State S E)}

private theorem table {T : Tbl A W F} (h : Table sem D₀ m true T) :
    SC.Pool.TblSides D₀ m.inside m.outside T := by
  constructor
  · rintro a Q (⟨e, hit⟩ | ⟨e, hit⟩)
    · exact (h.lock a Q e hit).original
    · exact (h.thread a Q e hit).original
  · rintro a Q p (hit | hit) off
    · exact (h.lock _ _ _ hit).no_inside off
    · exact (h.thread _ _ _ hit).no_inside off
  · rintro a Q p (hit | hit) off
    · exact (h.lock _ _ _ hit).no_outside off
    · exact (h.thread _ _ _ hit).no_outside off

theorem to_sides (h : Invariant sem E D₀ true m s) :
    SC.Pool.Sides E D₀ m.ids m.inside m.outside s := by
  have r := h.reserved
  have i := h.separated
  refine ⟨h.known, r.initial, r.ids, r.inside, r.outside, i.disjoint.initialIn.symm,
    i.disjoint.initialOut.symm, i.disjoint.threads, ?_, table i.table, ?_, ?_, observer_keys i, ?_⟩
  · intro a ha
    obtain ⟨⟨c, p⟩, hit⟩ := FMap.mem_dom_iff.mp ha
    exact (i.threads.live a c p hit).1
  · intro a c p hit ha
    exact (selected_keys i ha hit).mono_left Finset.subset_union_left
  · intro a c p hit ha
    exact (other_keys i ha hit).mono_left Finset.subset_union_left
  · intro a y p hit
    exact ⟨(i.threads.result a y p hit).1 rfl, (result_keys i hit).mono_left Finset.subset_union_left⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem track_fresh (path : Path M sem E s es t) :
    ∀ a ∈ (track m es).ids, a ∈ m.ids ∨ a ∉ s.1 := by
  induction path generalizing m with
  | nil => exact fun _ ha => Or.inl ha
  | cons k _ ih =>
    intro a ha
    rcases ih a ha with old | fresh
    · cases k with
      | observer => exact Or.inl old
      | @thread D B N σ τ b q z _ _ dis =>
        by_cases who : b ∈ m.ids
        · simp only [advance, Sides.after, Sides.selected, Sides.add, decide_eq_true who,
            ↓reduceIte, Finset.mem_union, Finset.mem_inter] at old
          rcases old with h | ⟨h, _⟩
          · exact Or.inl h
          · exact Or.inr fun x => Finset.disjoint_left.mp dis h (Finset.mem_union_left _ x)
        · exact Or.inl (by simpa [advance, Sides.after, Sides.selected, Sides.add, who] using old)
    · right
      cases k <;> exact fun h => fresh (Finset.mem_union_left _ (Finset.mem_union_left _ h))

end SSA.Pool.RoundSides.Cut.Proofs
