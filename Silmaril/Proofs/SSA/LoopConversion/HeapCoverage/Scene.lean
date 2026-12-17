module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Moves

/-! A finite allowance of old heap addresses for a history.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History

/-- The observer controls the table. Until it consumes the result, keep
the old addresses that have never been occupied by its side of the pool. -/
structure Scene (A F : Type) where
  tbl : Tbl A (Heap A) F
  seen : Finset A
  room : Finset A
  taken : Bool

namespace Scene

@[expose] def init (T : Tbl A (Heap A) F) (U : Finset A) : Scene A F := ⟨T, U, U, false⟩

@[expose] def cost (s : Scene A F) : ℕ := if s.taken then 0 else s.room.card + 1

variable (S X t o k)
@[expose] noncomputable def sketch (s : Scene A F) : Cfg A S (Heap A) F X :=
  if s.taken then blank S X s.tbl else hole S X s.tbl t o k

variable {X} (sem)
@[expose] noncomputable def used (T : Tbl A (Heap A) F) (g : Part A (Heap A) F) : Finset A := by
  classical
  exact if fit : Fits sem (hole S Unit T t o k) g then fit.choose.1.dom else ∅

omit [Nominal A X] [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] in
theorem used_eq {z g : Part A (Heap A) F} (f : FitsAt sem (hole S X T t o k) g z) :
    used S sem t o k T g = z.1.dom := by
  have f' : FitsAt sem (hole S Unit T t o k) g z := fitsAt_one_cast f
  have ex : Fits sem (hole S Unit T t o k) g := ⟨_, f'⟩
  rw [used, dite_eq_left ex, ex.choose_spec.unique f']

@[expose] noncomputable def next (s : Scene A F) (e : Event E) : Scene A F :=
  let T' := tableStep sem s.tbl (E.part e.src) e.label (E.part e.dst)
  ⟨T', s.seen ∪ e.made ∪ e.label.given, s.room \ used S sem t o k T' (E.part e.dst),
    s.taken || collects e.label⟩

@[expose] noncomputable def read (s : Scene A F) (w : List (Event E)) : Scene A F :=
  w.foldl (next S sem t o k) s

variable {S sem t o k}
omit [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] [MulAction (FinPerm A) E.Q] in
theorem snoc (s : Scene A F) (w : List (Event E)) (e : Event E) :
    read S sem t o k s (w ++ [e]) = next S sem t o k (read S sem t o k s w) e := by
  simp [read, List.foldl_append]

omit [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] [MulAction (FinPerm A) E.Q] in
theorem stable {s : Scene A F} {e : Event E} (min : s.cost ≤ (next S sem t o k s e).cost) :
    (next S sem t o k s e).cost = s.cost ∧ (next S sem t o k s e).taken = s.taken ∧
      (s.taken = false → (next S sem t o k s e).room = s.room) := by
  let v := next S sem t o k s e
  have sub : v.room ⊆ s.room := Finset.sdiff_subset
  change s.cost ≤ v.cost at min
  change v.cost = s.cost ∧ v.taken = s.taken ∧ (s.taken = false → v.room = s.room)
  cases h : s.taken with
  | true => simp [v, next, cost, h]
  | false =>
    have n : v.taken = false := by
      cases eq : v.taken
      · rfl
      · simp [cost, h, eq] at min
    have eq : v.room = s.room := Finset.eq_of_subset_of_card_le sub (by simpa [cost, h, n] using min)
    simp [cost, eq, h, n]

end Scene

/-- An actual endpoint with its public table, reservation and allowable footprint. -/
structure View (t : A) (o : Option F) (k : Tok A F) (sem : F → Set (Part A (Heap A) F))
    (s : Scene A F) (E : Pool.Env A (Heap A) F X) [MulAction (FinPerm A) E.Q]
    (v : Finset A × Cfg A S (Heap A) F X × E.Q) : Prop where
  kn : Known E v.1 v.2.1 v.2.2
  fit : Fits sem v.2.1 (E.part v.2.2)
  sub : s.seen ⊆ v.1
  sketch : Known E s.seen (s.sketch X S t o k) v.2.2
  shape : if s.taken then v.2.1 = blank S X s.tbl else
    ∃ c h, v.2.1 = waiting s.tbl t o k c h ∧ h.dom ∩ s.seen ⊆ s.room

variable {s : Scene A F} {v u : Finset A × Cfg A S (Heap A) F X × E.Q}

theorem View.step (hl : ∀ a, M.LocalAct a) (a : View t o k sem s E v) (st : (sys M sem E).step v u) :
    View t o k sem s E u := by
  have kn := Known.step Heap.w1 a.kn st
  obtain ⟨K, σ, r⟩ := v
  obtain ⟨known, fit, sub, sketch, shape⟩ := a
  dsimp only at shape
  split at shape
  · subst σ
    cases st with
    | mk _ act _ => exact (Finset.notMem_empty _ act.mem_pool).elim
  · obtain ⟨c, h, rfl, allowed⟩ := shape
    obtain ⟨c', h', eq, shrinks⟩ := step_waiting hl known st
    cases st with
    | mk _ act _ =>
      refine ⟨kn, act.fits fit, (sub.trans Finset.subset_union_left).trans Finset.subset_union_left, sketch, ?_⟩
      rw [ite_eq_right (by assumption)]
      refine ⟨c', h', eq, fun i hi => ?_⟩
      obtain ⟨new, publicName⟩ := Finset.mem_inter.mp hi
      exact allowed (Finset.mem_inter.mpr ⟨shrinks (Finset.mem_inter.mpr ⟨new, sub publicName⟩), publicName⟩)

end SSA.LoopConversion.HeapCoverage.Proofs
