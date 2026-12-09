module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Flat.Defs

/-! # Whole raw trees are finer than validity

`k : unit → unit` is a request. Two flat tables with no rows and one exit:
- `passT`: `br exit (k ())` passes the reply through;
- `litT`: `let y = k () in br exit ()` returns the literal unit.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary

inductive UOp where
  | k
  deriving DecidableEq

instance : HasTy UOp (Ty Unit) := ⟨fun _ => .unit, fun _ => .unit⟩
instance : HasEff UOp Bool := ⟨fun _ => true⟩

abbrev nilC : BoundCtx (Ty Unit) 0 := .nil

def passT : FiniteCFG UOp 0 1 0 := ⟨.br 0 (.op UOp.k .unit), Fin.elim0⟩
def litT : FiniteCFG UOp 0 1 0 := ⟨.let₁ (.op UOp.k .unit) (.br 0 .unit), Fin.elim0⟩

def wp : Witness passT nilC Fin.elim0 (fun _ => .unit) where
  entry := .br 0 ⟨_, .op (f := UOp.k) .unit⟩
  block i := i.elim0

def wl : Witness litT nilC Fin.elim0 (fun _ => .unit) where
  entry := .let₁ ⟨_, .op (f := UOp.k) .unit⟩ (.br 0 ⟨_, .unit⟩)
  block i := i.elim0

theorem rp : entryCheck passT = true := by decide +kernel
theorem rl : entryCheck litT = true := by decide +kernel

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Boundary
