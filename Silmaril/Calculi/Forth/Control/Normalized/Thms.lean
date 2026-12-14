module

public import Silmaril.Calculi.Forth.Control.Normalized.Defs
public import Silmaril.Calculi.Forth.Control.Thms
public import Silmaril.Calculi.ForspControlCategory.Normalized.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Normalized

/-! # Finite mutable paths and every successful Forth output -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env)
local notation "Eval" => LambdaSSA.Semantics.Region.Eval
open Silmaril.SSA.LambdaRTL (CFG)
open ForspControlCategory.Normalized (Encoding)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} [DecidableEq V] [DecidableEq K]
  {n k : Nat} {g : CFG V K F} {exits : List K} {names : Fin n → V} {ctx : BoundCtx τ n}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}
  {store : V → Value α} {env : Env α} {s t : σ} {x : Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : List (Cell E.Atom)} {out : Store E.Atom E.State} {p : Program E.Atom E.Op}

variable (H : Exact rel ambient (E.instr raw))
  (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
include H ok inputs

/-- Every successful store arises from a finite mutable path. The graph
returns an external label position, payload and primitive state. -/
theorem compiled_iff :
    Effects.Exec rules rel (.start p (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        out = ⟨.jump k (E.value x) :: xs, E.world t⟩ :=
  Proofs.compiled_iff E H ok inputs

/-- Pointwise equivalence, including on nonempty stack suffixes. -/
theorem compiled_at :
    Effects.Exec rules rel (.start p (.val (E.packet n env) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔ returns (rtlOutcomes raw g exits store) s (k, x) t :=
  Proofs.compiled_at E H ok inputs

/-- An arbitrary Forth continuation receives precisely these transfers. -/
theorem append_iff (q : Program E.Atom E.Op) :
    Effects.Exec rules rel (.start (p ++ q) (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        Effects.Exec rules rel (.start q (.jump k (E.value x) :: xs) (E.world t)) (.ok out) :=
  Proofs.append_iff E H ok inputs q

omit ok in
/-- The same machine behavior at the actual open positional table. -/
theorem positional_at (hc : NamedFlat.compile g exits names = some code) :
    Effects.Exec rules rel (.start (emit E.opcode ctx code.erase) (.val (E.packet n env) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔
      Eval (transitions raw) env code.erase s k x t :=
  (compiled_at E H (by rw [compile?, hc]; rfl) inputs).trans (compile_eval_iff hc inputs)

end Silmaril.Calculi.Forth.Control.Normalized
