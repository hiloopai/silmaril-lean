module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs

/-! # Two polling loops with different state spaces

Over one captured `x : unit`, with the effectful `poll : unit → unit + unit`:

- `pollBody` (state `unit`): poll `x`; on `inl` continue, on `inr y` exit
  with `y`;
- `parityBody` (state `unit + unit`): the same polls and exits, but each
  `inl` reply flips a parity bit kept in the state.

`pollLoop` and `parityLoop` iterate them. Both poll without bound: every
`inl` reply takes the back edge, so neither unfolds finitely.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty PollOp
local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))

/-- The parity state. -/
abbrev Par : Ty Unit := .coprod .unit .unit

/-- The captured `x`. -/
abbrev xCtx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc .unit

/-- Over `x, s`: poll `x`; `inl` continues at `()`, `inr y` exits with `y`. -/
abbrev pollBody : LTm 2 := .let₁ (.op .poll (.bv 1)) (.case (.bv 0) (.inr .unit) (.inl (.bv 0)))

/-- Over `x, s`: poll `x`; `inl` continues at the flipped parity `s`, `inr y` exits with `y`. -/
abbrev parityBody : LTm 2 :=
  .let₁ (.op .poll (.bv 1)) (.case (.bv 0) (.inr (.case (.bv 2) (.inr .unit) (.inl .unit))) (.inl (.bv 0)))

/-- The polling loop, started at `()`. -/
def pollLoop : LetIter.LocallyNameless.Tm Empty PollOp 1 :=
  .iter (Morphism.CaseIter.embed .unit) (Morphism.CaseIter.embed pollBody)

/-- The parity polling loop, started at parity `inl ()`. -/
def parityLoop : LetIter.LocallyNameless.Tm Empty PollOp 1 :=
  .iter (Morphism.CaseIter.embed (.inl .unit)) (Morphism.CaseIter.embed parityBody)

/-- `pollBody` is typed over any state type, with continuation state `unit`. -/
def pollBodyD (T : Ty Unit) : LDer (xCtx.snoc T) pollBody (.coprod .unit .unit) :=
  .let₁ (A := .coprod .unit .unit) (.op (f := PollOp.poll) (.bv (ι := 1)))
    (.case (A := .unit) (B := .unit) (.bv (ι := 0)) (.inr .unit) (.inl (.bv (ι := 0))))

/-- `parityBody` is typed at parity state. -/
def parityBodyD : LDer (xCtx.snoc Par) parityBody (.coprod .unit Par) :=
  .let₁ (A := .coprod .unit .unit) (.op (f := PollOp.poll) (.bv (ι := 1)))
    (.case (A := .unit) (B := .unit) (.bv (ι := 0))
      (.inr (.case (A := .unit) (B := .unit) (.bv (ι := 2)) (.inr .unit) (.inl .unit)))
      (.inl (.bv (ι := 0))))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
