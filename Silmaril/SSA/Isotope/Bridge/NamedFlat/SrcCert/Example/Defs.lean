module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.SrcCert.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Cert.Example.Thms

/-! # `twoReqR` and `splitR`, certified from source rows

#8115 certified the elaborations of `twoReqR` and `splitR` by hand-written
SSA row certificates. Here they are certified from RTL source rows:
- `twoReqR`'s block `0` is the source row
  `cons r1 poll () p (unit + unit) r1 (last tail)`, that is
  `r1 := poll(()); p := r1; tail`, with the intermediate state
  `p : unit + unit` stated. The `tail` is the written one-request
  continuation, which reads `p` and the capture `x`.
- Every other block is a `last` row: its written one-request body.

The certificates themselves (`twoReqT.cert`, `splitT.cert`) are computed by
`toORow` from these rows.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.SrcExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open ObserveExample (N)
open CertExample (twoReqBlock pollBack twoReqR splitR twoReqG splitG capCtx exitD capCtx_enum)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

/-- The written continuation of `twoReqR`'s block `0`: the second request,
which reads the capture `x` and returns `p`. -/
def tailBody : CFG.Body (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  .let1 (N 2) (.app .poll .unit) (.term (.case (.val (.var (N 2))) (N 3)
    (.case (.val (.var (N 7))) (N 5) (.br (N 1) .unit) (N 6) (.br (N 0) .unit))
    (N 8) (.br (N 9) (.var (N 4)))))

/-- `twoReqR`'s source rows. -/
def twoSrc : Fin 2 → SrcRow (ULift.{1} Nat) (ULift.{1} Nat) PollOp Unit :=
  ![.cons (N 1) .poll .unit (N 4) UU (.var (N 1)) (.last tailBody), .last pollBack.body]

/-- `splitR`'s source rows: its written one-request blocks. -/
def splitSrc : Fin 3 → SrcRow (ULift.{1} Nat) (ULift.{1} Nat) PollOp Unit :=
  fun j => .last (splitR.blocks[j]).2.body

/-- `twoReqR`, source-certified. -/
def twoReqT : SrcTable (ULift.{1} Nat) (ULift.{1} Nat) Unit PollOp (.term (.br (N 0) .unit)) (N 0, twoReqBlock)
    [(N 1, pollBack)] [N 9] ![N 7] capCtx exitD where
  R _ := Un
  rows := twoSrc
  g := twoReqG
  accepted := CertExample.twoReqR_elaborateCaptures'
  hbody j := by fin_cases j <;> rfl
  hwf j := by fin_cases j <;> decide
  hsome j := by fin_cases j <;> rfl
  henum
    | 0 => ⟨.coprod .unit .unit, trivial⟩
    | 1 => trivial
  hrow _ := .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

/-- `splitR`, source-certified. -/
def splitT : SrcTable (ULift.{1} Nat) (ULift.{1} Nat) Unit PollOp (.term (.br (N 0) .unit))
    (N 0, ⟨N 0, .let1 (N 1) (.app .poll .unit) (.term (.br (N 2) (.var (N 1))))⟩)
    [(N 1, pollBack), (N 2, ⟨N 4, .let1 (N 2) (.app .poll .unit) (.term (.case (.val (.var (N 2))) (N 3)
        (.case (.val (.var (N 7))) (N 5) (.br (N 1) .unit) (N 6) (.br (N 0) .unit))
        (N 8) (.br (N 9) (.var (N 4)))))⟩)] [N 9] ![N 7] capCtx exitD where
  R := ![Un, Un, UU]
  rows := splitSrc
  g := splitG
  accepted := CertExample.splitR_elaborateCaptures'
  hbody j := by fin_cases j <;> rfl
  hwf j := by fin_cases j <;> decide
  hsome j := by fin_cases j <;> rfl
  henum j := by fin_cases j <;> trivial
  hrow j := by fin_cases j <;> first | exact .unit | exact .coprod .unit .unit
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  da := .unit
  hfa := rfl

end Silmaril.Isotope.Bridge.NamedFlat.SrcExample
