module

public import Silmaril.SSA.ClosedPoolSafety.Conflict.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Conflict.Counterexample

/-! Partial-mode effect transfer can admit a blocked run, even with only the standard equations. -/

public section

namespace SSA.ClosedPoolSafety

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The closed precondition and stoup of T1′, with the effect of return. -/
theorem conflict_typed :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star .top) Fx.one)
        Conflict.program ((Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp) Fx.one) :=
  Proofs.conflict_typed

/-- The precondition holds for the empty owned heap and empty tokens. -/
theorem conflict_initial :
    (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      ((Ref.obsA (thr 𝔸) [] ⊤ ∅).star .emp).sat PUnit.unit :=
  Proofs.conflict_initial

/-- The two concrete steps leading to a stuck pool. -/
theorem conflict_two_steps (w : Heap 𝔸) :
    ∃ (l : 𝔸) (σ₁ σ₂ : St 𝔸 (model 𝔸).sig PUnit),
      (model 𝔸).M.PoolStep (closedPool (Conflict.program (𝔸 := 𝔸))) w {l} σ₁ w ∧
      (model 𝔸).M.PoolStep σ₁ w ∅ σ₂ (w.set l (Val.num 0)) ∧
      (model 𝔸).M.PoolStuck σ₂ (w.set l (Val.num 0)) :=
  Proofs.conflict_two_steps w

/-- In every initial heap the optional inhale can occupy the required cell. -/
theorem conflict_blocked (w : Heap 𝔸) :
    (model 𝔸).M.PoolDeadlocks (closedPool (Conflict.program (𝔸 := 𝔸))) w :=
  Proofs.conflict_blocked w

/-- The two hypotheses for unrestricted effect transfer with the stronger
predicate are jointly impossible for the standard model and its equations. -/
theorem no_allRuns_equality (E : EqSem (thr 𝔸)) :
    ¬ (E.Sat (allRuns equivariant noInvent Heap.w1 localAct) (eff 𝔸) (ax 𝔸) false ∧
      E.KeepsEff (allRuns equivariant noInvent Heap.w1 localAct)) :=
  Proofs.no_allRuns_equality E

/-- A concrete closed instance. The effect has `nb`, yet the scheduler can block. -/
theorem conflict_on_empty :
    Fx.one.has .nb ∧ (model ℕ).M.withSched.Blocked (run (closedPool (Conflict.program (𝔸 := ℕ)))) emp :=
  ⟨trivial, Machine.blocked_of_poolDeadlocks (Machine.withGhost_equivariant equivariant)
    (conflict_blocked emp)⟩

end SSA.ClosedPoolSafety
