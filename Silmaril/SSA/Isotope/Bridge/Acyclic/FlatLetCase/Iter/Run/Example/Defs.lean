module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Repeating effectful and silently divergent flat graphs

- `pollG`: one captured variable `x`. The entry jumps to the block with `x`.
  The block calls the effectful primitive `poll x : unit + unit`; on `inl` it
  jumps back to itself with the *captured* `x`, and on `inr y` it exits with
  `y`. The back edge is reachable and taken once per `inl` reply, so the
  number of visible calls is unbounded.
- `spinG`: the block jumps to itself with its own parameter and never calls
  anything: silent divergence.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

/-- One effectful primitive. -/
inductive PollOp : Type
  | poll

instance : HasTy PollOp (Ty Unit) := ⟨fun _ => Ty.unit, fun _ => .coprod .unit .unit⟩

/-- `poll` is effectful at every purity level below `true`. -/
instance : HasEff PollOp Bool := ⟨fun _ => true⟩

/-- Poll the captured value until the reply is `inr`. -/
def pollG : FiniteCFG PollOp 1 1 1 :=
  ⟨.br 0 (.bv 0), fun _ => .let₁ (.op .poll (.bv 1)) (.case (.bv 0) (.br 0 (.bv 3)) (.br 1 (.bv 0)))⟩

/-- Spin without effects. -/
def spinG : FiniteCFG PollOp 1 1 0 := ⟨.br 0 .unit, fun _ => .br 0 (.bv 0)⟩

/-- Continue after a `poll` reply: `inl` repeats `again`, `inr y` exits with `y`. -/
def pollNext {F : Type → Type} {α X : Type} (again : Silmaril.Elgot.ITree.Tree F X)
    (exit : Silmaril.Isotope.Value α → Silmaril.Elgot.ITree.Tree F X) :
    Silmaril.Isotope.Value α → Silmaril.Elgot.ITree.Tree F X
  | .inl _ => again
  | .inr y => exit y
  | _ => Silmaril.Elgot.ITree.diverge

/-- The typed exchange `poll () ↦ inl ()`. -/
def evInl : LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp := ⟨.poll, (), .inl ()⟩

/-- The typed exchange `poll () ↦ inr ()`. -/
def evInr : LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp := ⟨.poll, (), .inr ()⟩

/-- Row and exit types (both `unit`; the packed exit type is `unit + empty`). -/
abbrev rowU : Fin 1 → Ty Unit := fun _ => .unit

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
