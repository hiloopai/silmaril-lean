module

public import Mathlib.Algebra.BigOperators.Finprod
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Defs

/-! Mathematical bags on tagged function graphs, after the pinned `Bags` module.

A bag is a graph whose outputs are positive integers. These denotations are
noncomputable and range over arbitrary, possibly infinite, domains. An
executable enumeration is a separate representation with its own agreement
theorem. -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Graph

/-- `IsABag(B)`: every output is a positive integer. The domain may be infinite. -/
def IsBag (g : Graph.{u}) : Prop :=
  ∀ x y, g.relates x y → ∃ n : Nat, 0 < n ∧ y = Value.integer n

/-- `CopiesIn(e, B)` on a graph: the stored output on the domain and `0` elsewhere. -/
noncomputable def copies (g : Graph.{u}) (x : Value.{u}) : Value.{u} :=
  (g.lookup x).getD (.integer 0)

/-- The natural number of copies. It is the multiplicity on bags and zero off the domain. -/
noncomputable def count (g : Graph.{u}) (x : Value.{u}) : Nat :=
  ((g.copies x).asInt.getD 0).toNat

/-- `SetToBag(S) == [e \in S |-> 1]`. -/
noncomputable def setToBag (s : SetData.{u}) : Graph.{u} :=
  ofFn s (fun _ => .integer 1)

/-- `B1 (+) B2` from the pinned body. `numeric` decides `+` on non-integer outputs,
so the equation is the reference one on arbitrary graphs. -/
noncomputable def bagSum (numeric : Unspecified.{u}) (g h : Graph.{u}) : Graph.{u} :=
  ofFn (g.domain.union h.domain) (fun x => Value.add numeric (g.copies x) (h.copies x))

/-- `DSum[S]` in the pinned `Sum` body: the total count over the members of `S`. -/
noncomputable def partialCount (g : Graph.{u}) (s : SetData.{u}) : Nat :=
  ∑ᶠ x ∈ s.elements, g.count x

/-- Total multiplicity, defined exactly on bags with a finite domain. -/
noncomputable def bagCardinality (g : Graph.{u}) : Option Nat :=
  open Classical in
  if g.IsBag ∧ g.domain.Finite then some (g.partialCount g.domain) else none

end Graph

inductive BagOp where
  | bagCardinality
  deriving DecidableEq, Repr

/-- Fix one policy across valuations. `BagCardinality` uses it on non-functions,
non-bags and bags with an infinite domain. -/
abbrev BagPolicy := BagOp → Value.{u} → Value.{u}

noncomputable def Value.bagCardinality (invalid : BagPolicy.{u}) (v : Value.{u}) : Value.{u} :=
  match v.asFunction.bind Graph.bagCardinality with
  | some n => integer (Int.ofNat n)
  | none => invalid .bagCardinality v

end Silmaril.Logic.Temporal.TLA.Data.Tagged
