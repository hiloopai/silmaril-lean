module

public import Silmaril.Calculi.ForspControl.Defs
import Silmaril.Proofs.Calculi.ForspControl.Regions

/-!
# Finite operational soundness of control flow in Forsp

Use `spec_supports` for arbitrary source relations or `handler_supports`
and `Returns.run` to obtain executable results. The proofs require only
the instruction steps used by the source evaluation.
-/

public section
namespace Silmaril.Calculi.ForspControl

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {s t u : W} {v : Value α}

theorem spec_supports : Supports (spec input instr) input instr := fun h => h

theorem handler_supports (op : Op α Φ W) :
    Supports (Forsp.graph (handler input op)) input (fun f a s b t => op f a s = some (b, t)) :=
  Proofs.handler_supports op

/-- The installed environment is obtained by executing the three definitions. -/
theorem prelude_sound (H : Supports rel input instr) (xs : Code α Φ) :
    Fragment rel prelude primitives xs s library xs s :=
  Proofs.prelude_eval H

/-- Run a compiled program from the primitive dictionary alone. -/
theorem Returns.withPrelude {code : Code α Φ} (h : Returns rel code s v t)
    (H : Supports rel input instr) (xs : Code α Φ) :
    ∃ n, Forsp.Runs rules rel n (.start (.list (prelude ++ code)) primitives xs s)
      (.done ⟨library, box v :: xs, t⟩) := by
  obtain ⟨_, init⟩ := prelude_sound H xs (s := s) code
  obtain ⟨_, run⟩ := h xs
  exact ⟨_, init.append run⟩

/-- The branch whose thunk is discarded has no execution premise. The
condition may change the world but must leave the saved thunks intact. -/
theorem choose_sound (H : Supports rel input instr)
    {cond yes no xs ys : Code α Φ} {e₁ e₂ : Bindings α Φ} {q : Bool}
    (test : ∀ tail, Fragment rel cond library tail s e₁ (flag q :: tail) t)
    (selected : Fragment rel (if q then yes else no) library xs t e₂ ys u) :
    Fragment rel (choose cond yes no) library xs s library ys u :=
  Proofs.choose_eval H Proofs.installed test selected

/-- Simple expressions with effectful tests and lexical bindings. -/
theorem expr_sound (H : Supports rel input instr) {a : Expr α Φ}
    (h : Expr.Eval instr input a s v t) : Returns rel (expr 0 a) s v t :=
  fun xs => (Proofs.expr_prefix H h Proofs.initial xs).finish

/-- Every native λSSA term evaluation has a matching finite Forsp run. -/
theorem term_sound (H : Supports rel input instr) {a : Tm Φ}
    (h : Isotope.LambdaSSA.Semantics.Tm.Eval instr input a s v t) :
    Returns rel (term 0 a) s v t :=
  fun xs => (Proofs.term_prefix H h Proofs.initial xs).finish

/-- Includes arbitrary nested CFGs, mutual recursion and every external exit. -/
theorem region_sound (H : Supports rel input instr) {r : Region Φ} {k : Nat}
    (h : Isotope.LambdaSSA.Semantics.Region.Eval instr input r s k v t) :
    Returns rel (region 0 r) s (transfer k v) t :=
  fun xs => (Proofs.region_prefix H h Proofs.initial xs).finish

@[simp] theorem decode_transfer (k : Nat) (v : Value α) :
    decode (transfer k v) = some (k, v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [transfer, decode, ih]

/-- Once enough fuel is supplied, the shared executor returns the exact
store in the simulation theorem at every larger budget. -/
theorem Returns.run {op : Op α Φ W} {code : Code α Φ}
    (h : Returns (Forsp.graph (handler input op)) code s v t) (xs : Code α Φ) :
    ∃ n, ∀ fuel ≥ n, Forsp.run rules (handler input op) fuel (.start (.list code) library xs s) =
      .done ⟨library, box v :: xs, t⟩ := by
  obtain ⟨n, hn⟩ := h xs
  refine ⟨n, fun _ le => (Forsp.run_terminal_iff ?_).mp ⟨n, le, hn⟩⟩
  exact True.intro

/-- Executable counterpart from just the primitive bindings. -/
theorem Returns.runWithPrelude {op : Op α Φ W} {code : Code α Φ}
    (h : Returns (Forsp.graph (handler input op)) code s v t) (xs : Code α Φ) :
    ∃ n, ∀ fuel ≥ n, Forsp.run rules (handler input op) fuel
      (.start (.list (prelude ++ code)) primitives xs s) = .done ⟨library, box v :: xs, t⟩ := by
  obtain ⟨n, hn⟩ := h.withPrelude (handler_supports op) xs
  refine ⟨n, fun _ le => (Forsp.run_terminal_iff ?_).mp ⟨n, le, hn⟩⟩
  exact True.intro

end Silmaril.Calculi.ForspControl
