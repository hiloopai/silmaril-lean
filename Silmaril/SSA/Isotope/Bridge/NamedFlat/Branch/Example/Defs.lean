module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Branch.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs

/-! # A real RTL table: a request, then a capture-driven silent branch

The signature is #8140's `query : unit + unit → unit + unit`, fully visible.
There is one read-only capture register `κ = N 7 : unit + unit`, and the
ordered exits are `[N 8, N 9]`.

`spinR`:
- block `N 0` (visible): `r := query(κ); br N1 ()`. The request operand is
  the capture.
- block `N 1` (silent): `case κ x { br N2 () } y { br N9 () }`. On `inl` it
  enters the two-row silent cycle; on `inr` it takes the second ordered exit.
- blocks `N 2`, `N 3` (silent): `br N3 ()` and `br N2 ()`, a two-row cycle.

`retR`, the variant: block `N 0` is `r := query(κ); br N8 ()`. It returns
through the first exit after the same request.

`spinG` and `retG` are their capture-exposing elaborations.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.BranchExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev Reg := ULift.{1} Nat

/-- Block `N 0`: `r := query(κ); br N1 ()`. -/
def reqBlock : CFG.Block Reg Reg QOp := ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.term (.br (N 1) .unit))⟩

/-- Block `N 1`: `case κ x { br N2 () } y { br N9 () }`. -/
def routeBlock : CFG.Block Reg Reg QOp :=
  ⟨N 11, .term (.case (.val (.var (N 7))) (N 20) (.br (N 2) .unit) (N 21) (.br (N 9) .unit))⟩

def cycA : CFG.Block Reg Reg QOp := ⟨N 12, .term (.br (N 3) .unit)⟩
def cycB : CFG.Block Reg Reg QOp := ⟨N 13, .term (.br (N 2) .unit)⟩

def spinR : CFG Reg Reg QOp :=
  ⟨.term (.br (N 0) .unit), [(N 0, reqBlock), (N 1, routeBlock), (N 2, cycA), (N 3, cycB)]⟩

/-- Block `N 0` of the variant: `r := query(κ); br N8 ()`. -/
def retBlock : CFG.Block Reg Reg QOp := ⟨N 10, .let1 (N 1) (.app .query (.var (N 7))) (.term (.br (N 8) .unit))⟩

def retR : CFG Reg Reg QOp := ⟨.term (.br (N 0) .unit), [(N 0, retBlock)]⟩

abbrev exits : List Reg := [N 8, N 9]

/-- The single read-only capture `κ : unit + unit`. -/
abbrev capβ : BoundCtx (Ty Unit) 1 := (BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU

/-- The elaboration of `spinR`. -/
def spinG : LambdaSSA.FiniteCFG QOp 4 2 1 :=
  ⟨.br 0 .unit, ![.let₁ (.op .query (.bv 1)) (.br 1 .unit), .case (.bv 1) (.br 2 .unit) (.br 5 .unit),
    .br 3 .unit, .br 2 .unit]⟩

/-- The elaboration of `retR`. -/
def retG : LambdaSSA.FiniteCFG QOp 1 2 1 := ⟨.br 0 .unit, ![.let₁ (.op .query (.bv 1)) (.br 1 .unit)]⟩

abbrev spinSilent : Fin 4 → Bool := ![false, true, true, true]
abbrev retSilent : Fin 1 → Bool := ![false]

end Silmaril.Isotope.Bridge.NamedFlat.BranchExample
