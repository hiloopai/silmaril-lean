module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Outcomes
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Evaluation

/-! # Adequacy for stateful, nondeterministic finite execution -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.SSA.LambdaRTL
open LambdaSSA (FiniteCFG VCtx LCtx)
open LambdaSSA.Semantics
open Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)

universe u v
variable {σ α V K : Type u} {F : Type v} {raw : Erasure.Primitive (May σ) F α}
  {env : Env α} {s t : σ} {i : Nat} {x : Value α}

theorem stuck_bind {A B : Type u} (k : A → May σ B) : (stuck >>= k) = stuck :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.stuck_bind k

/-- Shape errors contribute no successful outcome. -/
def mayFailure (σ : Type u) : Failure (May σ) :=
  ⟨stuck, stuck_bind⟩

theorem term_returns_iff (a : LambdaSSA.Tm F) :
    returns (Erasure.term stuck raw env a) s x t ↔ Tm.Eval (transitions raw) env a s x t :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.term_iff a

/-- This includes nested recursive tables, untyped terms and empty blocks. -/
theorem region_returns_iff (r : LambdaSSA.Region F) :
    returns (Erasure.region stuck stuck raw env r) s (i, x) t ↔
      Region.Eval (transitions raw) env r s i x t :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.region_iff r

theorem outcomes_eq (r : LambdaSSA.Region F) :
    outcomes raw env r = Erasure.region stuck stuck raw env r :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.returns_ext fun _ (_, _) _ => (region_returns_iff r).symm

variable [DecidableEq V] [DecidableEq K] {g : CFG V K F} {exits : List K}
  {store : V → Value α} {n : Nat} {names : Fin n → V}
  {code : FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}

/-- Finite paths characterize the whole result, including the register store. -/
theorem paths_iff (out : CFG.Cyclic.Transfer V K (Value α)) :
    paths raw g store s out t ↔ returns (CFG.Cyclic.run (erasureModel raw stuck) g store) s out t :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.paths_iff raw g store s t out

theorem rtlOutcomes_eq :
    rtlOutcomes raw g exits store = rtlRun (mayFailure σ) raw g exits store :=
  Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization.rtlOutcomes_eq raw g store exits

/-- Mutable paths and Isotope evaluation agree on all finite outcomes,
including the primitive state. No typing or determinism is required. -/
theorem compile_eval_iff (ok : NamedFlat.compile g exits names = some code)
    (inputs : ∀ i, env i.val = store (names i)) :
    (∃ out, paths raw g store s out t ∧ treeExitNumber exits (obs out) = (i, x)) ↔
      Region.Eval (transitions raw) env code.erase s i x t := by
  change returns (rtlOutcomes raw g exits store) s (i, x) t ↔ _
  rw [rtlOutcomes_eq, compile_erased (mayFailure σ) raw ok inputs]
  exact region_returns_iff _

variable {κ : Type u} [AtomValues κ] [HasTy F (Ty κ)] [HasEff F Bool]
attribute [local instance] typeModel
variable {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r : LambdaSSA.Region F}
  {M : InstructionModel F (Ty κ) Bool (May σ)} {prim : Erasure.Primitive (May σ) F (Atoms κ)}

/-- The native typed Kleisli arrow and the inductive evaluator agree for
any exactly typed region, independently of its origin. -/
theorem denoteAt_returns_iff (compatible : Compatible M prim) (hr : LambdaSSA.Region.HasType Γ r L)
    {ρ : Monadic.Env Γ} {env : Env (Atoms κ)} (encoding : EncodesEnv ρ env) {x : Value (Atoms κ)} :
    returns (denoteAt M hr ρ) s (i, x) t ↔ Region.Eval (transitions prim) env r s i x t := by
  rw [denoteAt_eq (mayFailure σ) compatible hr encoding]
  exact region_returns_iff r

end Silmaril.Isotope.Bridge.NamedFlat.Normalization
