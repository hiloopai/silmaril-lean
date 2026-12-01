module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Abort.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Abort.Example

/-! # Aborts on empty replies and in dead branches

- `haltAbort_src`, `haltLet_src`, `stopAbort_src`: `abort halt(x)` is in the
  fragment through `ShapeSrc.abort` on the bare request `halt(x)`; its
  sequenced spelling is a request with no reply shape.
- `complete`: `src_iff` for `abort halt(x)` against any witnessed term.
- `haltAbort_let`, `haltAbort_keep`: `abort halt(x)` is natively
  `let r = halt(x) in abort r`, and `let r = halt(x) in keep(x)`.
- `haltAbort_observed`: it differs from `()`: the request is not erased.
- `halt_stop_separate`: `abort halt(x)` and `abort stop(x)` differ.
- `pollAbort_src`, `poll_equal`: after `r ← poll(x)` with
  `poll : atom → atom + empty`, the branch `inr e ⇒ abort e` is never
  reached: it needs no witness, and any other branch there is natively equal.
- `deadAbort_src`, `deadKeep_src`, `dead_equal`: over a context with a slot
  of type `empty`, every typed term is in the fragment (`ShapeSrc.dead`),
  and any two are natively equal.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := AbOp) false := ExampleProofs.pureSum

theorem haltAbort_src : ShapeSrc (false : Bool) oneAtom .unit haltAbort := ExampleProofs.haltAbort_src
theorem stopAbort_src : ShapeSrc (false : Bool) oneAtom .unit stopAbort := ExampleProofs.stopAbort_src
theorem haltLet_src : ShapeSrc (false : Bool) oneAtom .unit haltLet := ExampleProofs.haltLet_src
theorem pollAbort_src : ShapeSrc (false : Bool) oneAtom .unit pollAbort := ExampleProofs.pollAbort_src
theorem deadAbort_src : ShapeSrc (false : Bool) deadCtx .unit deadAbort := ExampleProofs.deadAbort_src
theorem deadKeep_src : ShapeSrc (false : Bool) deadCtx .unit deadKeep := ExampleProofs.deadKeep_src

theorem complete {u : Tm Empty AbOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit) (d₂ : Derivation AbOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom haltAbort u .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete hu d₁ d₂

theorem haltAbort_let : AbortEquiv false Γ₀ oneAtom haltAbort haltLet .unit := ExampleProofs.haltAbort_let
theorem haltAbort_keep : AbortEquiv false Γ₀ oneAtom haltAbort haltKeep .unit := ExampleProofs.haltAbort_keep

theorem haltAbort_observed (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit)
    (d₂ : Derivation AbOp Γ₀ oneAtom .unit .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.haltAbort_observed d₁ d₂

theorem halt_stop_separate (d₁ : Derivation AbOp Γ₀ oneAtom haltAbort .unit)
    (d₂ : Derivation AbOp Γ₀ oneAtom stopAbort .unit) : ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.halt_stop_separate d₁ d₂

theorem poll_equal : AbortEquiv false Γ₀ oneAtom pollAbort pollKeep .unit := ExampleProofs.poll_equal
theorem dead_equal : AbortEquiv false Γ₀ deadCtx deadAbort deadKeep .unit := ExampleProofs.dead_equal

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample
