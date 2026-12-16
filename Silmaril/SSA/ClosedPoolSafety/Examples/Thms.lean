module

public import Silmaril.SSA.ClosedPoolSafety.Examples.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Examples.Programs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Examples.Choice
import Silmaril.Proofs.SSA.ClosedPoolSafety.Examples.Transfer

/-! Standard-model instances and the distinction between the two segment predicates. -/

public section

namespace SSA.ClosedPoolSafety

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (thr 𝔸)}

/-- A derivation in both modes, without equation premises. -/
theorem forkDetach_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
        forkDetach (Ref.obsA (thr 𝔸) [] ⊤ ∅) detachFx) :=
  Proofs.forkDetach_der μ

theorem detachFx_nb : detachFx.has .nb :=
  ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩

/-- Nonblocking from the partial derivation and a finite exit from the total one. -/
theorem forkDetach_runs (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Blocked (run (closedPool (forkDetach (𝔸 := 𝔸)))) g ∧
    ∃ B v, (model 𝔸).M.PoolExits (closedPool (forkDetach (𝔸 := 𝔸))) g B PUnit.unit v :=
  Proofs.forkDetach_runs g

/-- Krishnaswami’s cell-transfer and join program has a run returning 1. -/
theorem prog1_exit (g : Heap 𝔸) :
    ∃ B v, (model 𝔸).M.PoolExits (closedPool (prog1 (𝔸 := 𝔸))) g B (Val.num 1) v :=
  Proofs.prog1_exit g

/-- Krishnaswami’s lock-sharing program has a finite pool exit. -/
theorem prog2_exit (g : Heap 𝔸) :
    ∃ B x v, (model 𝔸).M.PoolExits (closedPool (prog2 (𝔸 := 𝔸))) g B x v :=
  Proofs.prog2_exit g

/-- Even in the standard model, the original segment predicate allows a blocked run. -/
theorem mayBlock_counterexample (D : Finset 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.psiNb PUnit D mayBlock h ∧ (model 𝔸).Mt.Blocked mayBlock h ∧
      ¬ mustNb (model 𝔸).Mt PUnit D mayBlock h :=
  Proofs.mayBlock_counterexample D h

/-- The original thread-level predicate can hold even when the one-thread pool blocks. -/
theorem mayBlock_pool (h : Heap 𝔸) :
    (model 𝔸).Mt.PiSafe (thr 𝔸).sem (stdPsi (model 𝔸) .nb) (thrGen .nb)
      (fun _ => Set.univ) (fun _ => ∅) (supp h) (Tree.thrF mayBlock) (h, emp) ∧
    (model 𝔸).M.PoolDeadlocks (St.init (Tree.thr mayBlock)) h :=
  Proofs.mayBlock_pool h

/-- The new-inhale equation transfers a nonblocking effect to a ghost operation. -/
theorem inhaleName_der :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (.arr (.base SBase.loc) .top Fx.one) inhaleName .top (Fx.detNb.both Fx.one)) :=
  Proofs.inhaleName_der

/-- Even with effect transfer, availability of the empty resource gives all-runs progress. -/
theorem inhaleName_runs (w : Heap 𝔸) :
    ¬ (model 𝔸).M.PoolDeadlocks (closedPool (inhaleName (𝔸 := 𝔸))) w :=
  Proofs.inhaleName_runs w

end SSA.ClosedPoolSafety
