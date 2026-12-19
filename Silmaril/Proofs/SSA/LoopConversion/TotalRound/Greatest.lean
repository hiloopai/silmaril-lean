module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Choices

/-! A greatest rank at the end of an exact observer word.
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
  {s t : Pos S E} {w : List (Event E)}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
  (br : LocalDivergence.FiniteBranching M sem X)

include hw he hs br in
/-- If the endpoints have no greatest element, an optimal first step
must keep deferring the next letter. This forces reachable divergence. -/
theorem greatest (kn : Known E s.1 s.2.1 s.2.2)
    (gd : ∀ x, (sys M sem E).Reach s x → Good M sem x.1 x.2.1 (E.part x.2.2))
    (nd : ∀ x, (sys M sem E).Reach s x → ¬ (sys M sem E).Div x)
    (hit : ∃ x, Along M sem E w s x) :
    ∃ y, Along M sem E w s y ∧ ∀ x, Along M sem E w s x →
      Sys.MarkRank.Below (sys M sem E) x (sys M sem E) y := by
  let U := sys M sem E
  let Best (w : List (Event E)) (s : Pos S E) :=
    ∃ y, Along M sem E w s y ∧ ∀ x, Along M sem E w s x → Sys.MarkRank.Below U x U y
  suffices ∀ t, U.Reach s t → (∃ x, Along M sem E w t x) → Best w t by
    exact this s (.refl _) hit
  clear hit
  induction w with
  | nil => exact fun t _ _ => ⟨t, .refl _, fun _ hx k => pass_of_reach k (forgetting hx)⟩
  | cons e w ih =>
    intro t path non
    by_contra fail
    apply nd t path
    refine ⟨fun z => U.Reach s z ∧ (∃ x, Along M sem E (e :: w) z x) ∧ ¬ Best (e :: w) z,
      ⟨path, non, fail⟩, ?_⟩
    rintro z ⟨reach, hit, no⟩
    rcases best_step hw he hs br (Known.reach hw reach kn) (gd z reach) hit with
      ⟨v, st, keep⟩ | ⟨v, mv, keep⟩
    · obtain ⟨a, ha, _⟩ := keep _ hit.choose_spec
      refine .inr ⟨v, st, reach.trans (.step st), ⟨a, ha⟩, ?_⟩
      rintro ⟨b, hb, all⟩
      refine no ⟨b, joins ((Along.refl z).step st) hb, fun x hx => ?_⟩
      obtain ⟨y, hy, cmp⟩ := keep x hx
      exact fun k h => all y hy k (cmp k h)
    obtain ⟨a, ha, _⟩ := keep _ hit.choose_spec
    obtain ⟨b, hb, all⟩ := ih v (reach.trans (.move mv.real)) ⟨a, ha⟩
    exfalso
    refine no ⟨b, joins ((Along.refl z).move e mv) hb, fun x hx => ?_⟩
    obtain ⟨y, hy, cmp⟩ := keep x hx
    exact fun k h => all y hy k (cmp k h)

include hw he hs br in
/-- After each finite history choose an endpoint carrying all the
tests of each source endpoint. The observer can branch arbitrarily. -/
theorem includes_of_no_div (kn : Known E t.1 t.2.1 t.2.2)
    (gd : ∀ x, (sys M sem E).Reach t x → Good M sem x.1 x.2.1 (E.part x.2.2))
    (nd : ∀ x, (sys M sem E).Reach t x → ¬ (sys M sem E).Div x)
    (cover : ∀ l x, Along M sem E l s x → ∃ y, Along M sem E l t y) :
    Includes M sem E s w t w := by
  let U := sys M sem E
  have transfer (k : Test.{u}) (l : List (Event E)) (v : Pos S E)
      (p : Along M sem E l s v) (yes : Pass U k v) :
      ∃ y, Along M sem E l t y ∧ Pass U k y := by
    induction k generalizing l v with
    | all I f ih =>
      obtain ⟨y, h, top⟩ := greatest hw he hs br kn gd nd (cover l v p)
      refine ⟨y, h, fun i => ?_⟩
      obtain ⟨z, hz, ok⟩ := ih i l v p (yes i)
      exact top z hz _ ok
    | more k ih =>
      obtain ⟨_, y, path, m, tail⟩ := yes
      obtain ⟨r, h⟩ := reach_iff.mp path
      obtain ⟨e, run, bit⟩ : ∃ e : Event E, Along M sem E (r ++ [e]) v y ∧ e.mark = true := by
        cases m with
        | @mk D σ τ q q' B N a _ hf he hm ok fresh =>
          exact ⟨⟨q, B, a, true, q'⟩, h.move _ (.mk hf ⟨he, rfl⟩ hm ok fresh), rfl⟩
      obtain ⟨b, hb, ok⟩ := ih _ _ (joins p run) tail
      obtain ⟨z, pre, post⟩ := divides hb
      obtain ⟨j, ⟨i, x, mv⟩, r'⟩ :=
        marked_path post ⟨e, List.mem_append_right _ (List.mem_singleton_self _), bit⟩
      exact ⟨z, pre, i, j, x, mv, pass_of_reach k r' ok⟩
  intro x hx
  obtain ⟨y, hy, top⟩ := greatest hw he hs br kn gd nd (cover w x hx)
  refine ⟨y, hy, fun k yes => ?_⟩
  obtain ⟨z, hz, ok⟩ := transfer k w x hx yes
  exact top z hz k ok
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
