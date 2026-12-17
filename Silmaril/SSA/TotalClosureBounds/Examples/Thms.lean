module

public import Silmaril.SSA.TotalClosureBounds.Invariant.Thms
public import Silmaril.SSA.UniformTotal.Example.Thms
public import Silmaril.SSA.RunEffectInvariant.Thms
import Silmaril.Proofs.SSA.TotalClosureBounds.Examples

/-! Independent Silmaril proofs for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/total-runs.md` §10.5 at
`60339516e2b6f1faa0aac140207081adfca4c53e`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.TotalBounds.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

/-- The admitted return and the re-locking witness meet T↓. -/
theorem done_below : (SSA.Ref.scTotBelow T).ValidReg out done pre :=
  Proofs.Closure.done_below

/-- Enlarging the witness reservation does not repair this invariant.
Even the run-validity clause of hereditary closure fails. -/
theorem not_done_cl : ¬ (SSA.Ref.scTotCl T).ValidReg goal done start :=
  Proofs.Closure.not_done_cl

/-- Counterexample to unrestricted pointwise read-only strengthening
with starts. Even weakening the conclusion to T⇓ fails. -/
theorem closure_counterexample :
    (∀ γ : (model ℕ).env Γ, ∀ q ∈ pre.sat γ, ∀ D,
      HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1) ∧
    (SSA.Ref.scTotBelow T).ValidReg out done pre ∧
    V4b3f8f5b.SC.CEffRegR out done pre Fx.one ∧ Fx.one.ro ∧
    ¬ (SSA.Ref.scTotBelow T).ValidReg goal done start ∧
    ¬ (SSA.Ref.scTotCl T).ValidReg goal done start :=
  Proofs.Closure.closure_counterexample

end SSA.Pool.TotalBounds.Example

namespace SSA.RunEffects.TotalInvariant

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped Pointwise ProdAlg

/-- Every admitted precondition holding of the fork/join program fits a still observer. -/
theorem pre_fits {γ : (model ℕ).env Γ} {q : LPart ℕ (Heap ℕ) T.Fml}
    (hq : q ∈ pre.sat γ) (D : Finset ℕ) :
    Pool.HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 :=
  Proofs.Closure.pre_fits hq D

/-- Even the exit assertion fixing the empty lockset works. Each input of
G1 carries only heap state, so every allowed lockset covers its held locks. -/
theorem strengthened_below : (SSA.Ref.scTotBelow T).ValidReg target parallel start :=
  Proofs.Closure.strengthened_below

end SSA.RunEffects.TotalInvariant
