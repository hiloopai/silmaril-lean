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
    ∀ i x r, σ.pool.val i ≠ some (Tree.ret x, r) :=
  N7.never_returns n E he hf hr

-- The singleton counterexample survives the fifth test, but violates
-- run totality even in a still, empty environment.
example (D : Finset A) :
    NoFault.EquivS M sem (fun _ => ∅) D (N7.wait 1) (N7.wait 0) emp ∧
    ¬ NoFault.RunTotal M sem Set.univ (fun _ => ∅) D (N7.wait 1) emp :=
  ⟨N7.noFault_wait 1 0, N7.not_total 1⟩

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

-- Five open observations agree. Invariant safety at the exact exit does
-- not transfer back from the single write, even with a different lock formula.
example : NoFault.EquivS M sem (fun _ => ∅) {l} (N8.wide l) (N8.serial l) p₀ ∧
    (M).SafeDRev sem (fun _ => {(.num 2, Outbox.N5.part l (.num 2))})
      (fun _ => ∅) {l} (N8.serial l) p₀ ∧
    ∀ R, ¬ (M).SafeDRev sem (fun _ => {z | z.1 = .num 2}) (fun _ => ∅) {l} (N8.program l R) p₀ :=
  ⟨N8.noFault_serial (Finset.mem_singleton_self _), N8.serial_safe (Finset.mem_singleton_self _),
    (N8.separation (Finset.mem_singleton_self _)).2⟩

-- Reach an empty pool without changing the environment or its table.
example (E : Pool.Env A (Heap A) (Std.Fml A) (Val A)) {q t T o D}
    (hf : Fits sem (Cfg.one T t (N8.wide l) p₀ o) (E.part q)) :
    Ends M sem E D (Cfg.one T t (N8.wide l) p₀ o) q
      (Cfg.oneRet T t (.num 2) (Outbox.N5.part l (.num 2)) o) q := by
  obtain ⟨K, hr⟩ := N8.finish_steps (D := D) hf
  exact ⟨rfl, K, hr.reach⟩

-- Quantify over replacements of the lock invariant and both entry/stop
-- pairs. Even the post that excludes just 3 is impossible.
example : ¬ ∃ R F G, (M).SafeDRev sem (fun _ => {z | z.1 ≠ .num 3})
    (fun _ => ∅) {l} (N8.annotated l R F G) p₀ := by
  intro h
  exact (N8.annotation_iff (Finset.mem_singleton_self _)).mp h (.num 3) rfl

-- The value is unknown, but its relation to the returned cell is expressible.
example : ∃ R F G, (M).SafeDRev sem (fun _ => {z | z.2 = Outbox.N5.part l z.1})
    (fun _ => ∅) {l} (N8.annotated l R F G) p₀ :=
  (N8.annotation_iff (Finset.mem_singleton_self _)).mpr fun _ => rfl

-- The same obstruction holds for any tree with the released erasure.
example (c : N8.Code A) (he : c.forget = (N8.wide l).forget) :
    ¬ (M).SafeDRev sem (fun _ => {z | z.1 = .num 2}) (fun _ => ∅) {l} c p₀ := by
  obtain ⟨R, F, G, rfl⟩ := N8.forget_iff.mp he
  exact N8.no_annotations
