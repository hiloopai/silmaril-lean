module

public import Silmaril.SSA.EffectResults.Examples.Defs
import Silmaril.Proofs.SSA.EffectResults.Examples.Cases

/-! Countermodels at Neel Krishnaswami's standard heap model. -/

public section

namespace SSA.EffectResults

open Nom SepAlg Ref SSA.Std Machine ClosedPoolSafety
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Both modes admit the nonblocking choice program. -/
theorem choose_typed (μ : Mode) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (.arr (.sum .unit .unit) .top Fx.one) choose
        (Ref.obsA (thr 𝔸) [] ⊤ ∅) (Fx.nbOnly.both Fx.one)) :=
  Proofs.choose_typed μ

/-- Both tags are possible finite pool exits from every heap. -/
theorem choose_exits (w : Heap 𝔸) (b : PUnit ⊕ PUnit) :
    (model 𝔸).M.PoolExits (closedPool (choose (𝔸 := 𝔸))) w ∅ b w :=
  Proofs.choose_exits w b

/-- Nonblocking need not give a singleton, even modulo fresh-name restriction. -/
theorem choose_outcomes (w : Heap 𝔸) :
    Result (choose (𝔸 := 𝔸)) w .nb ∧ ¬ ∃ o, outcomes (choose (𝔸 := 𝔸)) w = some {o} :=
  Proofs.choose_outcomes w

/-- Read-only results permit heap changes at an intermediate configuration. -/
theorem conflict_changes_heap :
    Result (Conflict.program (𝔸 := 𝔸)) emp .ro ∧
      ∃ σ w, (model 𝔸).M.PoolReaches (closedPool (Conflict.program (𝔸 := 𝔸))) emp σ w ∧
        w ≠ emp ∧ (model 𝔸).M.PoolStuck σ w :=
  Proofs.conflict_changes_heap (𝔸 := 𝔸)

/-- Nonblocking permits reachable thread nodes. Allocation exposes a fork. -/
theorem detach_threads (w : Heap 𝔸) :
    Result (forkDetach (𝔸 := 𝔸)) w .nb ∧
      ¬ NoThreads (model 𝔸).M (closedPool (forkDetach (𝔸 := 𝔸))) w :=
  Proofs.detach_threads w

end SSA.EffectResults
