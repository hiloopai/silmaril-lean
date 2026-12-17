module

import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Finite.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import Silmaril.SSA.KrishnaswamiDec16.Conc.Mach.Thms
import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

/-!
# Neel Krishnaswami's loop uniformity rules on runs

Silmaril client, 2026-12-17. See `docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md`.
-/

namespace SSA.Std.UnifRunsExample

open Nom SepAlg Ref Pool
open scoped ProdAlg
noncomputable section

variable {N : Type} [DecidableEq N] [Infinite N]

private abbrev One := PUnit.{1}
private abbrev State (X : Type) := X ⊕ One
private abbrev Body (N X : Type) [DecidableEq N] [Infinite N] :=
  State X → Tree (thrSigF N (Fml N) (modelD16 N).sig).R (One ⊕ State X)

-- Run one feedback round from the left tag, then exit from the right tag.
private def tick (X : Type) : Body N X
  | .inl _ => .ret (.inr (.inr .unit))
  | .inr _ => .ret (.inl .unit)

private def eraseName : State N → State One
  | .inl _ => .inl .unit
  | .inr u => .inr u

private theorem supported {X : Type} [Nominal N X] :
    FunSupports (↑(∅ : Finset N) : Set N) (tick (N := N) X) := by
  rintro π _ (x | y) <;> rw [tick, Tree.smul_ret] <;> rfl

private theorem tick_valid {X : Type} [Nominal N X] (D : Finset N) (x : State X)
    (p : Part N (Heap N) (Fml N)) :
    ValidRuns (modelD16 N).Mt (thrD16 N).sem (fun _ => sumPost Set.univ Set.univ)
      (fun _ => ∅) D (tick X x) p := by
  cases x <;> refine ValidRuns.ret (fun π _ => ?_) (fun _ _ => trivial)
  all_goals
    rw [Tree.smul_ret]
    rfl

private theorem hyp :
    UnifHypR (modelD16 N).Mt (thrD16 N).sem (fun _ => Set.univ) (fun _ => Set.univ)
      ∅ (tick N) (tick One) eraseName where
  hW := Heap.w1
  hM := ModelD16.mt_persAct localActD16 Heap.w1
  hE := mt_equivariantD16
  hI := mt_noInventD16
  hsem := (thrD16 N).sem_smul
  hJ := fun _ _ _ => Set.Subset.rfl
  hJ' := fun _ _ _ => Set.Subset.rfl
  hcs := supported
  hcs' := supported
  hτs := by rintro π _ (x | y) <;> rfl
  hc := fun D x p _ _ _ => tick_valid D x p
  hc' := fun D x p _ _ _ => tick_valid D x p
  hτJ := fun _ _ _ _ => trivial

private theorem body_order (D : Finset N) (x : State N) (p : Part N (Heap N) (Fml N)) :
    EquivRet (modelD16 N).Mt (thrD16 N).sem D
      (Tree.bind (tick N x) (Tree.rmap eraseName)) (tick One (eraseName x)) p := by
  have same : Tree.bind (tick (N := N) N x) (Tree.rmap eraseName) = tick One (eraseName x) := by
    cases x <;> rw [tick, Tree.ret_bind] <;> rfl
  rw [same]
  have v : ValidRuns (modelD16 N).Mt (thrD16 N).sem (fun _ => Set.univ)
      (fun _ => ∅) D (tick One (eraseName x)) p :=
    (tick_valid D (eraseName x) p).conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  exact ⟨LeR.refl v, LeR.refl v⟩

private theorem entry (a : N) :
    Supports (↑({a} : Finset N) : Set N)
      (Tree.ret (Sum.inl a) : Tree (thrSigF N (Fml N) (modelD16 N).sig).R (State N)) := by
  intro π fix
  rw [Tree.smul_ret]
  change Tree.ret (Sum.inl (π a)) = _
  rw [fix a (Finset.mem_singleton_self a)]

-- No name retention is required for either forward finite observation.
example (a : N) :
    ShowsFinS (modelD16 N).Mt (thrD16 N).sem (fun _ => ∅) {a}
      (Tree.dagger (tick N) (.inl a)) (Tree.dagger (tick One) (.inl .unit)) emp :=
  showsFin_unif_runs hyp (fun D x p _ _ _ => (body_order D x p).1)
    (Finset.empty_subset _) (entry a) trivial

-- The map genuinely drops a name at the empty part.
example (a : N) :
    ¬ KeepsNames (∅ : Finset N) (Set.univ : Set (State N × Part N (Heap N) (Fml N))) eraseName := by
  intro keeps
  have test := keeps (Sum.inl a) emp trivial
  change supp (𝔸 := N) (Sum.inl a : State N) ⊆
    ∅ ∪ supp (Sum.inl PUnit.unit : State One) ∪ supp (emp : Part N (Heap N) (Fml N)) at test
  rw [Res.supp_inl, supp_name, Res.supp_inl, supp_punit, NomSepAlg.supp_emp] at test
  simpa using test (Finset.mem_singleton_self a)

end

end SSA.Std.UnifRunsExample
