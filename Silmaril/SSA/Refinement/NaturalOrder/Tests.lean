module

import Silmaril.SSA.Refinement.NaturalOrder.Thms

/-! Public clients for Neel Krishnaswami's standard-model examples. -/

open SSA SSA.Nom SSA.Pool SSA.SepAlg SSA.Refinement SSA.Refinement.NaturalOrder
open scoped SSA.ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] (l : A)
local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "p₀" => Outbox.N5.part l (Val.num 0)

-- Even self-comparison fails on the original domain.
example : ¬ LeSRev M sem (fun _ => ∅) {l} (N6.program l) (N6.program l) p₀ :=
  (N6.outside _).1

example : Outbox.Valid M sem (fun _ => {z | z.2 = p₀}) (fun _ => ∅) {l} (N6.program l) p₀ :=
  N6.runs (Finset.mem_singleton_self l)

example : ShowsLeS M sem (fun _ => ∅) {l} (Tree.ret .unit) (N6.program l) p₀ :=
  (N6.observations (Finset.mem_singleton_self l)).2

-- The return that would immediately follow the join is never live.
example (n : ℕ) (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) [MulAction (FinPerm A) E.Q]
    {D K q q' t T o σ} (he : Start E D T t emp o q)
    (hf : Fits sem (Cfg.one T t (N7.wait n) emp o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (N7.wait n) emp o, q) (K, σ, q')) :
    ∀ i x r, σ.pool.val i ≠ some (Tree.ret x, r) := by
  intro i x r hi
  have h := N7.equiv_bot (A := A) (D := D) n
  have hg := GoodRev.reach hr (good_one_of_safeDRev h.1.safe (Finset.Subset.refl D) (stopOk_empty _) hf)
  exact (live_return (N7.no_return n).returns (Finset.Subset.refl D) he (stopOk_empty _) hf hr hg.fits hi).2

-- This is an open run post on both the reply and the remaining resource.
example : Outbox.Valid M sem (fun _ => {(.num 2, Outbox.N5.part l (.num 2))})
    (fun _ => ∅) {l} (N8.wide l) p₀ :=
  N8.runs (Finset.mem_singleton_self _)

-- A numeric upper bound, even without any constraint on the heap or name replies.
example (R : Std.Fml A) :
    ¬ (M).SafeDRev sem (fun _ => {z | ∀ n, z.1 = .num n → n ≤ 2})
      (fun _ => ∅) {l} (N8.program l R) p₀ := by
  intro hs
  obtain ⟨_, h⟩ := N8.all_exits hs (.num 3)
  exact (by decide : ¬ 3 ≤ 2) (h 3 rfl)

example (R : Std.Fml A) (hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅)
    {l} (N8.program l R) p₀) : sem R = sem (Outbox.N5.occupied l) :=
  N8.invariant_eq hs
