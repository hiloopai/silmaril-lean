module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Defs
public import Silmaril.Calculi.ForspITree.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Thms
import Silmaril.Proofs.Calculi.ForspControlCategory.Normalized.Compiler

/-! # Finite mutable paths, positional evaluation and boxed Forsp runs -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open ForspControl Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Region (Eval)
open Silmaril.SSA.LambdaRTL (CFG obs)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} [DecidableEq V] [DecidableEq K]
  {n k : Nat} {g : CFG V K F} {exits : List K} {names : Fin n → V} {ctx : BoundCtx τ n}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}
  {store : V → Value α} {env : Env α} {s t : σ} {x : Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : Code E.Atom E.Op} {out : Store E.Atom E.Op E.State} {p : Program E.Atom E.Op}

/-- The compiler observes the actual open region, regardless of the ambient
Forsp inputs and the caller's stack suffix. -/
theorem positional_iff (H : Exact rel ambient (E.instr raw))
    (ok : NamedFlat.compile g exits names = some code) (inputs : ∀ i, env i.val = store (names i)) :
    ForspCategory.denote rules rel (emit E.opcode ctx code.erase) (E.start n env xs s) (.ok out) ↔
      ∃ k x t, Eval (transitions raw) env code.erase s k x t ∧ out = E.finish xs k x t :=
  Proofs.positional_iff E H ok inputs

variable (H : Exact rel ambient (E.instr raw))
  (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
include H ok inputs

/-- Exhaustive in the final store. The result includes primitive state but
projects away the mutable register file. -/
theorem compiled_iff :
    ForspCategory.denote rules rel p (E.start n env xs s) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧ out = E.finish xs k x t :=
  Proofs.compiled_iff E H ok inputs

theorem boxed_iff :
    ForspCategory.denote rules rel p (E.start n env xs s) (.ok (E.finish xs k x t)) ↔
      returns (rtlOutcomes raw g exits store) s (k, x) t :=
  Proofs.boxed_iff E H ok inputs

/-- A counted core execution to the given box exists exactly when there
is a finite mutable path with that first external position, payload and state. -/
theorem runs_iff :
    (∃ fuel, Forsp.Runs rules rel fuel (p.start (E.start n env xs s)) (.done (E.finish xs k x t))) ↔
      ∃ z, paths raw g store s z t ∧ NamedFlat.treeExitNumber exits (obs z) = (k, x) :=
  (ForspCategory.denote_iff_runs rules rel p _ (.ok _)).symm.trans (boxed_iff E H ok inputs)

theorem itree_iff :
    ForspITree.Returns rel (ForspITree.code rules p.body (E.start n env xs s)) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧ out = E.finish xs k x t :=
  ForspITree.code_iff.trans (compiled_iff E H ok inputs)

/-- An arbitrary balanced continuation receives the actual tagged transfer
and updated world. No other intermediate store can reach it. -/
theorem seq_iff (q : Program E.Atom E.Op) :
    ForspCategory.denote rules rel (p.seq q) (E.start n env xs s) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        ForspCategory.denote rules rel q (E.finish xs k x t) (.ok out) :=
  Proofs.seq_iff E H ok inputs q

end Silmaril.Calculi.ForspControlCategory.Normalized
