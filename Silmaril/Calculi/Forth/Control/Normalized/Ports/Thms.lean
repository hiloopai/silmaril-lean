module

public import Silmaril.Calculi.Forth.Control.Normalized.Thms
public import Silmaril.Calculi.Forth.Control.Category.Thms
import Silmaril.Proofs.Calculi.Forth.Control.Normalized.Ports

/-! # Every returned mutable exit can drive a positional port -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env)
open Silmaril.SSA.LambdaRTL (CFG)
open ForspControlCategory (Arrow)
open ForspControlCategory.Normalized (Encoding)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w}
  {n k l : Nat} {env : Env α} {s t : σ} {x : Value α}

variable [DecidableEq V] [DecidableEq K] {g : CFG V K F} {exits : List K} {names : Fin n → V}
  {ctx : BoundCtx τ n} {store : V → Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : List (Cell E.Atom)} {out : Store E.Atom E.State} {p q : Program E.Atom E.Op}

/-- Elaboration already checks the external port bound, even for untyped graphs. -/
theorem exit_lt (ok : compile? E.opcode g exits names ctx = some p)
    (inputs : ∀ i, env i.val = store (names i)) (src : returns (rtlOutcomes raw g exits store) s (k, x) t) :
    k < exits.length :=
  Proofs.exit_lt E ok inputs src

/-- The first graph supplies exactly the incoming port of the second arrow.
Use `compile_realizes` for a separately compiled positional table. -/
theorem append_ports (H : Exact rel ambient (E.instr raw))
    (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
    {f : Arrow E.Atom E.State exits.length l} (next : Realizes rel q f) :
    Effects.Exec rules rel (.start (p ++ q) (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ i : Fin exits.length, ∃ x t j, returns (rtlOutcomes raw g exits store) s (i.val, x) t ∧
        ((i, E.value x, E.world t), j) ∈ f.rel ∧ out = frame xs j :=
  Proofs.append_ports E H ok inputs next

end Silmaril.Calculi.Forth.Control.Normalized
