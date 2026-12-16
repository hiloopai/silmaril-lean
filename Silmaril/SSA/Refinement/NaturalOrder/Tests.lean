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
