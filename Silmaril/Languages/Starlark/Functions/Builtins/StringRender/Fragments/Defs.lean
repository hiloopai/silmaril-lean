module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A field contributes an unassembled plan. Keeping aggregate plans distinct
lets final preflight charge their quote inputs without changing scalar fields. -/
inductive FormatFragment where
  | piece (one : FormatPiece)
  | aggregate (pieces : List FormatPiece)

def FormatFragment.contents : FormatFragment → List UInt8
  | .piece one => one.contents
  | .aggregate pieces => pieces.flatMap FormatPiece.contents

def FormatFragment.size : FormatFragment → Nat
  | .piece one => one.size
  | .aggregate pieces => (pieces.map FormatPiece.size).sum

def FormatFragment.quoteCharge : FormatFragment → Nat
  | .piece _ => 0
  | .aggregate pieces => (pieces.map quoteInputSize).sum

def aggregateFieldError (quoted : Bool) : Error → Error
  | .builtinType (.stringRender _) leaf => .formatValue leaf quoted
  | error => error

/-- Spend the same depth and task allowance as a stock call, starting a new
active path. No output-size or quote-input check is done at field entry. -/
def renderFragment (heap : Heap) (quoted : Bool) (value : Lists.Value) : Except Error FormatFragment :=
  if usesRenderPlan value then
    ((scanAggregate heap .repr aggregateRenderWork [.visit aggregateRenderDepth [] value] []).mapError
      (aggregateFieldError quoted)).map FormatFragment.aggregate
  else (renderFormat quoted value).map FormatFragment.piece

/-- Both size-only checks run after the entire format plan succeeds. The
aggregate quote allowance is shared across aggregate fields, not scalar ones. -/
def packFragments (fragments : List FormatFragment) : Except Error Lists.Value :=
  if aggregateRenderWork < (fragments.map FormatFragment.quoteCharge).sum then .error .renderWorkLimit else do
    checkSequenceSize (fragments.map FormatFragment.size).sum
    return Lists.Value.ofStringBytes (fragments.flatMap FormatFragment.contents).toArray

end Silmaril.Languages.Starlark.Functions.Builtins
