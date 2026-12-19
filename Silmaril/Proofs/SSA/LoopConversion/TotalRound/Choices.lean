module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.RefineOrbits

/-! Optimal first steps along an exact observer word.
Independent lemmas for Neel Krishnaswami's SSA-v2 pool semantics. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
open Nom SepAlg Pool PoolTraces.History Sys.MarkRank
open scoped ProdAlg
noncomputable section
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {s t v : Pos S E} {e : Event E} {w : List (Event E)} {K : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem cases_path (p : Along M sem E w s v) :
    (w = [] ∧ s = v) ∨
    (∃ x, (sys M sem E).step s x ∧ Along M sem E w x v) ∨
    (∃ e l x, w = e :: l ∧ Take sem e s x ∧ Along M sem E l x v) := by
  induction p with
  | refl => exact .inl ⟨rfl, rfl⟩
  | step _ h ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨x, st, tail⟩ | ⟨e, l, x, rfl, first, tail⟩
    · exact .inr (.inl ⟨_, h, .refl _⟩)
    · exact .inr (.inl ⟨x, st, tail.step h⟩)
    exact .inr (.inr ⟨e, l, x, rfl, first, tail.step h⟩)
  | move e _ h ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨x, st, tail⟩ | ⟨f, l, x, rfl, first, tail⟩
    · exact .inr (.inr ⟨e, [], _, rfl, h, .refl _⟩)
    · exact .inr (.inl ⟨x, st, tail.move e h⟩)
    exact .inr (.inr ⟨f, l ++ [e], x, rfl, first, tail.move e h⟩)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem maximum (f : Finset (Pos S E × List (Event E))) (non : f.Nonempty) :
    ∃ a ∈ f, ∀ b ∈ f, Includes M sem E b.1 b.2 a.1 a.2 := by
  classical
  induction f using Finset.induction_on with
  | empty => simp at non
  | insert a f _ ih =>
    by_cases emp : f.Nonempty
    · obtain ⟨b, h, all⟩ := ih emp
      rcases includes_total (M := M) (sem := sem) (s := a.1) (w := a.2) (t := b.1) (l := b.2) with one | two
      · refine ⟨b, Finset.mem_insert_of_mem h, fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hh
        · exact one
        exact all c hh
      refine ⟨a, Finset.mem_insert_self .., fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hh
      · exact fun x p => ⟨x, p, fun _ h => h⟩
      exact (all c hh).trans two
    refine ⟨a, Finset.mem_insert_self .., fun c hc => ?_⟩
    obtain rfl := (Finset.mem_insert.mp hc).resolve_right (fun h => emp ⟨c, h⟩)
    exact fun x p => ⟨x, p, fun _ h => h⟩

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
  (br : LocalDivergence.FiniteBranching M sem X)

include hw he hs br in
/-- One actual first step preserves the whole set of attainable residual
demands. Consuming a letter need not be an optimal choice. -/
theorem best_step (kn : Known E s.1 s.2.1 s.2.2) (gd : Good M sem s.1 s.2.1 (E.part s.2.2))
    (p : ∃ x, Along M sem E (e :: w) s x) :
    (∃ t, (sys M sem E).step s t ∧ Includes M sem E s (e :: w) t (e :: w)) ∨
    (∃ t, Take sem e s t ∧ Includes M sem E s (e :: w) t w) := by
  classical
  obtain ⟨K, pins⟩ := anchors_of_path hw p.choose_spec kn
  obtain ⟨S₀, internal, hS⟩ := step_reps hw he hs br kn gd pins
  obtain ⟨T₀, external, hT⟩ := move_reps hw he hs kn (w := w) (fun f h => pins f (List.mem_cons_of_mem _ h)) e
  let V := (S₀.image fun y => (y, e :: w)) ∪ (T₀.image fun y => (y, w))
  have cover (x) (h : Along M sem E (e :: w) s x) :
      ∃ b ∈ V, ∃ y, Along M sem E b.2 b.1 y ∧ Sys.MarkRank.Below (sys M sem E) x (sys M sem E) y := by
    rcases cases_path h with ⟨impossible, _⟩ | ⟨z, st, t⟩ | ⟨f, l, z, eq, st, t⟩
    · cases impossible
    · obtain ⟨y, hy, all⟩ := hS z st
      exact ⟨(y, e :: w), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩), all x t⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain ⟨y, hy, all⟩ := hT z st
    exact ⟨(y, w), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩), all x t⟩
  obtain ⟨b, hb, _⟩ := cover p.choose p.choose_spec
  obtain ⟨a, ha, all⟩ := maximum (M := M) (sem := sem) V ⟨b, hb⟩
  have win : Includes M sem E s (e :: w) a.1 a.2 := by
    intro x hx
    obtain ⟨b, hb, y, hy, cmp⟩ := cover x hx
    obtain ⟨z, hz, enough⟩ := all b hb y hy
    exact ⟨z, hz, fun k h => enough k (cmp k h)⟩
  rcases Finset.mem_union.mp ha with l | r
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp l
    exact .inl ⟨y, internal y hy, win⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp r
  exact .inr ⟨y, external y hy, win⟩
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
