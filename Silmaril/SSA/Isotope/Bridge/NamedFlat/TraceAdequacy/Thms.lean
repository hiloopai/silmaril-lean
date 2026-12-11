module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Embedding.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.TraceAdequacy.Embedding

/-! # Primitive path adequacy across positional elaboration -/

@[expose] public section
namespace Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy

open Normalization Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
open LambdaSSA.Semantics

universe u v
variable {V K F α S W : Type u} {G : Type v} {M : Type u → Type u} [Monad M] [Iterate M]

/-- A bind-absorbing polymorphic failure has no possible return under
any Elgot embedding into stateful powersets. -/
theorem failure_stuck (zero : Failure M) (e : Embedding M (May S)) {A : Type u} :
    e.map (zero.bad : M A) = stuck :=
  Proofs.bad zero e

/-- Distinct polymorphic failures cannot be represented faithfully by
successful stateful returns alone. -/
theorem no_embedding {A : Type u} (p q : Failure M) (h : (p.bad : M A) ≠ q.bad) :
    ¬ Nonempty (Embedding M (May S)) := by
  rintro ⟨e⟩
  exact h (e.injective ((failure_stuck p e).trans (failure_stuck q e).symm))

/-- The positional evaluator is adequate on every erased region, including
nested recursive tables, for any such embedding of the primitive effects. -/
theorem embedded_iff (zero : Failure M) (e : Embedding M (May S)) (prim : Erasure.Primitive M G α)
    (env : Env α) (r : LambdaSSA.Region G) (s : S) (i : Nat) (y : Value α) (t : S) :
    returns (e.map (Erasure.region zero.bad zero.bad prim env r)) s (i, y) t ↔
      Region.Eval (lifted e prim) env r s i y t := by
  rw [Erasure.region_embedding, failure_stuck, failure_stuck]
  exact region_returns_iff r

/-- Shape failure gives no finite outcome, even if earlier steps emitted logs. -/
def logFailure (W : Type u) [Monoid W] : Failure (Finite W) :=
  ⟨Finite.ofOutcomes ∅, by exact Proofs.empty_bind⟩

section Logs

variable [Monoid W] (prim : Erasure.Primitive (Finite W) G α)

theorem writer_returns {A : Type u} (p : Finite W A) (s : W) (a : A) (t : W) :
    returns (Silmaril.Elgot.WriterT.stateEmbedding.map p) s a t ↔
      ∃ w, (a, w) ∈ p.outcomes ∧ s * w = t :=
  Proofs.writer_returns p s a t

theorem lifted_eq_emits : lifted Silmaril.Elgot.WriterT.stateEmbedding prim = emits prim :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    propext (writer_returns _ _ _ _)

/-- Starting from a prefix observes left multiplication, without any
cancellation or commutativity assumption on the log. -/
theorem prefix_iff (env : Env α) (r : LambdaSSA.Region G) (s : W) (i : Nat) (y : Value α) (t : W) :
    Region.Eval (emits prim) env r s i y t ↔
      ∃ w, ((i, y), w) ∈ (Erasure.region (logFailure W).bad (logFailure W).bad prim env r).outcomes ∧
        s * w = t := by
  rw [← lifted_eq_emits, ← embedded_iff (logFailure W), writer_returns]

theorem positional_eq (env : Env α) (r : LambdaSSA.Region G) :
    positional prim env r = Erasure.region (logFailure W).bad (logFailure W).bad prim env r := by
  apply Finite.outcomes_injective
  ext ⟨⟨i, y⟩, w⟩
  simp [positional, prefix_iff]

end Logs

section Typed

open Interaction.Typed (AtomValues typeModel EncodesEnv)
open LetIter.ProofRelevant.Semantics (InstructionModel)
attribute [local instance] typeModel

variable {κ : Type u} [AtomValues κ] [HasTy G (Ty κ)] [HasEff G Bool]
  {Γ : LambdaSSA.VCtx (Ty κ)} {L : LambdaSSA.LCtx (Ty κ)} {r : LambdaSSA.Region G}

/-- The same finite operational characterization applies to the typed
arrow whenever the primitive interpretation has a stateful embedding. -/
theorem denote_embedded_iff [LawfulMonad M] [LawfulElgotMonad M]
    (zero : Failure M) (e : Embedding M (May S))
    {m : InstructionModel G (Ty κ) Bool M} {raw : Erasure.Primitive M G (Atoms κ)}
    (compatible : Compatible m raw) (hr : LambdaSSA.Region.HasType Γ r L)
    {ρ : Monadic.Env Γ} {env : Env (Atoms κ)} (encoding : EncodesEnv ρ env)
    (s t : S) (i : Nat) (x : Value (Atoms κ)) :
    returns (e.map (denoteAt m hr ρ)) s (i, x) t ↔ Region.Eval (lifted e raw) env r s i x t := by
  rw [denoteAt_eq zero compatible hr encoding, embedded_iff]

variable [Monoid W] {m : InstructionModel G (Ty κ) Bool (Finite W)}
  {raw : Erasure.Primitive (Finite W) G (Atoms κ)}

/-- Adequacy of the actual typed Kleisli arrow on any open positional
region. No normalization or provenance premise occurs. -/
theorem denote_log_iff (compatible : Compatible m raw) (hr : LambdaSSA.Region.HasType Γ r L)
    {ρ : Monadic.Env Γ} {env : Env (Atoms κ)} (encoding : EncodesEnv ρ env)
    (i : Nat) (x : Value (Atoms κ)) (w : W) :
    ((i, x), w) ∈ (denoteAt m hr ρ).outcomes ↔ Region.Eval (emits raw) env r 1 i x w := by
  rw [denoteAt_eq (logFailure W) compatible hr encoding, ← positional_eq]
  rfl

end Typed

variable [DecidableEq V] [DecidableEq K] [LawfulMonad M] [LawfulElgotMonad M] [Monoid W]
  (E : TraceView M W) (zero : Failure M) (prim : Erasure.Primitive M F α) (g : CFG V K F)
  (exits : List K) (σ : V → Value α)

theorem named_adequacy : namedPaths E zero prim g exits σ = namedLeast E zero prim g exits σ :=
  rtlAdequate _ _ _ _ _

theorem namedLeast_eq : namedLeast E zero prim g exits σ = E.read (rtlBlocks zero prim g exits σ) := by
  rw [namedLeast, rtlLeast_eq, ← bind_pure_comp]
  rfl

variable {g exits σ} {n : Nat} {names : Fin n → V} {env : Env α}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}

/-- The least source solution and positional interpretation agree on
every observed external outcome at agreeing inputs. -/
theorem compile_least (ok : NamedFlat.compile g exits names = some code)
    (inputs : ∀ i, env i.val = σ (names i)) :
    namedLeast E zero prim g exits σ = E.read (Erasure.region zero.bad zero.bad prim env code.erase) := by
  rw [namedLeast_eq, rtlBlocks_eq_run, compile_erased zero prim ok inputs]

/-- Two independent primitive semantics agree on finite returns, with
the same external initial and final states. -/
theorem compile_state_iff (raw : Erasure.Primitive (May S) F α)
    (ok : NamedFlat.compile g exits names = some code) (inputs : ∀ i, env i.val = σ (names i))
    (s t : S) (i : Nat) (y : Value α) :
    (((i, y), t), .unit) ∈ namedPaths (TraceView.sets.state S) (mayFailure S) raw g exits σ (s, .unit) ↔
      Region.Eval (transitions raw) env code.erase s i y t := by
  rw [named_adequacy, compile_least _ _ _ ok inputs]
  exact region_returns_iff (raw := raw) (env := env) (s := s) (i := i) (x := y) (t := t) code.erase

/-- Finite primitive runs across normalization and elaboration, retaining
the ordered log. Only successful elaboration and agreement at captures
are needed here. -/
theorem compile_log_iff (raw : Erasure.Primitive (Finite W) F α)
    (ok : NamedFlat.compile g exits names = some code) (inputs : ∀ i, env i.val = σ (names i))
    (i : Nat) (y : Value α) (w : W) :
    ((i, y), w) ∈ namedPaths (TraceView.finite W) (logFailure W) raw g exits σ .unit ↔
      Region.Eval (emits raw) env code.erase 1 i y w := by
  rw [named_adequacy, compile_least _ _ _ ok inputs, ← positional_eq]
  rfl

end Silmaril.Isotope.Bridge.NamedFlat.TraceAdequacy
