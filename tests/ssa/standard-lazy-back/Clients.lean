module

import Silmaril.SSA.StandardLazyBack.Thms

/-! Public clients of Silmaril's independent results for Neel Krishnaswami's
standard SC heap and lazy observers. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.StandardLazyBack.Clients

open Pool Nom SepAlg Quiet
open V292a0645.SC.Pool (BackHyp PrAt LzBackT BackInvAt SafeActs)
open scoped Pointwise ProdAlg

attribute [local instance] StandardLazyBack.Quiet.resourceAlg

/-- Forget a value and return unit. Source and target result types can differ. -/
theorem forgetResult {A : Type} [DecidableEq A] [Infinite A]
    {E : Pool.Env A (Heap A) (Std.Fml A) Unit} [MulAction (FinPerm A) E.Q]
    {G : Finset A} (h : E.Named G) :
    BackHyp (Std.modelD16 A).Mt Std.Fml.sem E (fun _ : Val A => ()) Heap.dom G :=
  backHyp h (fun _ _ => rfl)

/-- An action making no name cannot acquire an address. -/
theorem noBinders {a : S.Act} {w v : Heap ℕ} {b : S.Ret a.kind}
    (h : M.ActStep a w ∅ b v) : v.dom ⊆ w.dom := by
  simpa only [Finset.union_empty] using ownAct h

/-- The observed liberal run starts at the *same* list and target as the relation. -/
theorem transferred :
    PrAt [] rest ∧ LzBackT M sem (observer 1) id [] ⟨∅⟩ D empty
      ((guarded 1).part (.inl rest)) rest target.1 target.2.1 target.2.2 ∧
    (sys M sem (liberal 1)).Inf target :=
  Quiet.transfer.2

/-- Even with every other premise of the guarded transfer, the old run cannot
supply the required guarded run. -/
theorem emptyBoundary :
    BackHyp M sem (observer 2) id Heap.dom D ∧
    Known (guarded 2) D empty (.inl rest) ∧
    BackInvAt M sem (observer 2) Heap.dom D resume (source empty, ⟨∅⟩) ∧
    (∀ v, (sys M sem (guarded 2)).Reach (source empty) v →
      v.2.1.out = FMap.empty ∧ SafeActs M v.2.1) ∧
    (sys M sem (historical 2)).Inf (source empty) ∧
    (sys M sem Learned.stopOnly).Inf (source empty) ∧
    ¬ (sys M sem (guarded 2)).Inf (source empty) :=
  ⟨Quiet.hypotheses 2, Quiet.known 2, Quiet.invariant 2, fun _ h => Quiet.reachable 2 h,
    Learned.emptyPool⟩

noncomputable abbrev root := Learned.one (Tree.ret ())

/-- The tree itself is supported here. All three systems fit and know this start. -/
theorem returning :
    Known (historical 2) D root (.inl rest) ∧ Known Learned.stopOnly D root (.inl rest) ∧
    Known (guarded 2) D root (.inl rest) ∧
    FitsAt sem root ((historical 2).part (.inl rest)) emp ∧
    FitsAt sem root (Learned.stopOnly.part (.inl rest)) emp ∧
    FitsAt sem root ((guarded 2).part (.inl rest)) emp ∧
    (sys M sem (historical 2)).Inf (source root) ∧
    (sys M sem Learned.stopOnly).Inf (source root) ∧
    ¬ (sys M sem (guarded 2)).Inf (source root) := by
  have hc : Supports (↑D : Set ℕ) (Tree.ret () : Thread) := fun π _ => Tree.smul_ret π ()
  obtain ⟨h, s, g⟩ := Learned.starts
  have hf := Learned.fits (Tree.ret ())
  exact ⟨h.known hc, s.known hc, g.known hc, hf, hf, hf, Learned.single _⟩

/-- The first historical mark grows the outside domain. Subsequent identical
marks can use the same pair without growing that domain again. -/
theorem historicalLoop :
    let next := ({0, 1}, root, Sum.inl rest)
    (sys M sem (historical 2)).move (source root) true next ∧
    (sys M sem (historical 2)).move next true next := by
  have hf : FitsAt sem root ((historical 2).part (.inl rest)) emp := Learned.fits _
  have step (d : Finset ℕ) : (sys M sem (historical 2)).move (d, root, .inl rest) true
      (d ∪ {0, 1} ∪ supp (emp : Heap ℕ), root, .inl rest) :=
    EMove.mk hf Learned.reported.1 (.quiet rfl) ⟨_, hf⟩ (Finset.disjoint_empty_left _)
  have grows : D ∪ {0, 1} = {0, 1} := by decide
  have first := step D
  have again := step {0, 1}
  rw [NomSepAlg.supp_emp, Finset.union_empty, grows] at first
  rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_self] at again
  exact ⟨first, again⟩

/-- The return can still take a pool step. No observer move is enabled afterward. -/
theorem afterReturn :
    ∃ v, (sys M sem (guarded 2)).step (source root) v ∧ v.2.1.out.val 0 = some ((), emp) ∧
      ∀ b w, ¬ (sys M sem (guarded 2)).move v b w := by
  have st : (sys M sem (guarded 2)).step (source root)
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), (root.dropThr 0).putOut 0 () emp, .inl rest) :=
    EStep.mk (Learned.fits _) (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  exact ⟨_, st, FMap.val_insert_self _ _ _, Learned.noMove_reachable (.step st)⟩

end SSA.StandardLazyBack.Clients
