module

public import Silmaril.SSA.Isotope.LetIter.Regroup.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Defs

/-! # Polling twice per iteration

With `pollBody0` (poll `()`; `inl` continues, `inr y` exits with `y`) as
both phases:

- `twoPoll`: the loop whose every iteration polls up to twice. It exits
  immediately after any `inr` reply, in either phase.
- `splitBody`: the LetCase form of its phase-split body on the phase state
  `unit + unit`, which polls once per step.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample

open RunExample (PollOp)
open QuotientExample (pollBody0 Par pollD0)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty PollOp
local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)

/-- Poll up to twice per iteration. -/
def twoPoll : LetIter.LocallyNameless.Tm Empty PollOp 0 :=
  .iter (Morphism.CaseIter.embed (.unit : LTm 0))
    (LetIter.LocallyNameless.Regroup.body2 (Morphism.CaseIter.embed pollBody0)
      (Morphism.CaseIter.embed pollBody0) (.bv 0))

/-- `pollBody0` one binder deeper; it does not read its input. -/
abbrev pollBody0' : LTm 2 := .let₁ (.op .poll .unit) (.case (.bv 0) (.inr .unit) (.inl (.bv 0)))

/-- The phase-split body, as LetCase code. -/
abbrev splitBody : LTm 1 :=
  .case (.bv 0) (.case pollBody0' (.inl (.bv 0)) (.inr (.inr (.bv 0))))
    (.case pollBody0' (.inl (.bv 0)) (.inr (.inl (.bv 0))))

/-- `pollBody0` under the phase-2 binder; it does not read its input. -/
abbrev pollBody0'' : LTm 2 := .let₁ (.op .poll .unit) (.case (.bv 0) (.inr .unit) (.inl (.bv 0)))

/-- The two-phase body of `twoPoll`, as LetCase code. -/
abbrev twoBody : LTm 1 := .case pollBody0 (.inl (.bv 0)) pollBody0''

/-- The exact typing of `twoBody`. -/
def twoD : LDer ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un) twoBody (.coprod Un Un) :=
  .case (A := Un) (B := Un) pollD0
    (.inl .bv) (.let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) .unit) (.case (A := Un) (B := Un) .bv (.inr .unit) (.inl .bv)))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample
