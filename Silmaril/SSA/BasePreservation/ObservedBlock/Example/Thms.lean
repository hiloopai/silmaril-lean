module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Example.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservedBlock.Example.Coverage

/-! # Replacing an old cell by one isolated allocation

A client in Neel Krishnaswami’s original base language.
See `docs/ssa/ssa-v2/comparisons/observed-block.md`. -/

public section
namespace SSA.BasePreservation.ObservedBlock.Example
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

/-- At every input, the private key occurs only in its own cell. -/
theorem hidden (γ : (model N).env Params) : IsolatedCell.Hidden (code N k).Q γ :=
  Proofs.hidden N k γ

/-- The old input is inhabited and every private witness escapes in the heap. -/
theorem live : ProducerTest.Escaping (code N k) :=
  Proofs.live N k

/-- The action checks only fresh replies. The output key need only avoid the old parameters. -/
theorem trial : Proven (ProtectedNames.trial (code N k)) :=
  Proofs.trial N k

/-- The original spelling fails both the key test and the relaxed relay test. -/
theorem outside : ¬ AllocationKeys.Check false (code N k).c ∧ ¬ ProtectedNames.Relayed false (code N k).c :=
  Proofs.outside N k

/-- No alternative trial derivation can use ordinary actions alone. -/
theorem needs_fresh :
    ¬ On (specs N) (HeapTypicality.effects N) (fun a => a ≠ .opFresh) (ProtectedNames.trial (code N k)) :=
  Proofs.needs_fresh N k

/-- Compare the original guarded code with the original specification after adding a location. -/
theorem comparison : Proven (ProducerTest.fresh (code N k)) :=
  isolated (f := SEOp.alloc) (body := dispose N Params) rfl (fun γ _ => hidden N k γ)
    ⟨Bool.noConfusion, trivial⟩ (trial N k)

end SSA.BasePreservation.ObservedBlock.Example
