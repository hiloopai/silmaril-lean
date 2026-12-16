module

public import Silmaril.SSA.ControlFlow.Examples.Fragments
public import Silmaril.SSA.ControlFlow.Hoare.Thms
public import Silmaril.SSA.ControlFlow.Native.Thms
import Silmaril.Proofs.SSA.ControlFlow.Examples

public section
namespace Silmaril.SSA.ControlFlow.Examples
open Silmaril.MLIR
open Silmaril.Logic.Hoare.Fragment

/-- Both branches agree on the result. RTL counts two lookups after the entry. -/
theorem select_agree (c : Bool) (x y : Word) :
    let v := if c then x else y
    let σ := registers c x y
    selectSSA.run eval 2 (inputs c x y) = some (.cons v .nil) ∧
    LambdaRTL.CFG.Cyclic.runFuel model selectRTL 2 σ =
      some (2, v, LambdaRTL.upd (LambdaRTL.upd σ .scratch (σ .cond)) .result v) ∧
    selectPC.run 2 (16, σ) = some (32, LambdaRTL.upd σ .result v) :=
  Proofs.SSA.ControlFlow.Examples.select_agree c x y

variable {X : Type} (route : Word → Word ⊕ X)

theorem fragment_agree (a : Input) :
    (fromSSA route).run a = Behavior.done (route (selected a)) ∧
    (fromRTL route).run a = Behavior.done (route (selected a)) ∧
    (fromPC route).run a = Behavior.done (route (selected a)) :=
  Proofs.SSA.ControlFlow.Examples.fragment_agree route a

/-- Replacing the SSA fragment by its register-transfer implementation
preserves the entire behavior under every continuation and exit policy. -/
theorem seq_agree {Y : Type} (next : (Program X).Code Word Y) (a : Input) :
    (Algebra.seq (fromSSA route) next).run a = (Algebra.seq (fromRTL route) next).run a ∧
    (Algebra.seq (fromRTL route) next).run a = (Algebra.seq (fromPC route) next).run a :=
  Proofs.SSA.ControlFlow.Examples.seq_agree route next a

/-- For a nonlocal exit the sequel need not terminate, or even be safe. -/
theorem total_select {Y : Type} (next : (Program X).Code Word Y)
    (p : Set Input) (q : Input → Set (Y ⊕ X)) :
    Silmaril.Logic.Hoare.Typed.TotalCorrectness (Kernel.semantics (fun A : Type => A) X).logic p
      (Algebra.seq (fromSSA route) next) q ↔
      ∀ a ∈ p, Behavior.before next.run False False (· ∈ q a) (route (selected a)) :=
  Proofs.SSA.ControlFlow.Examples.total_select route next p q

end Silmaril.SSA.ControlFlow.Examples
