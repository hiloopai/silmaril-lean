module

public import Init.Data.Rat.Basic

/-! # GNSS observation backend and partial fixes -/

@[expose] public section

namespace Silmaril.Science.GNSS.Fix

/-- Frame and datum identities have application-defined types.
An absent identity leaves that aspect of the coordinate unestablished. -/
structure SpatialReference (Datum Frame : Type) where
  datum : Option Datum
  frame : Option Frame
  deriving DecidableEq, Repr

/-- Identify the time origin, scale and source of a reported reading.
The source may identify a reporting path without identifying its physical clock. -/
structure TimeReference (Epoch Scale Source : Type) where
  epoch : Option Epoch
  scale : Option Scale
  source : Source
  deriving DecidableEq, Repr

structure Referenced (Value Reference : Type) where
  value : Value
  reference : Reference
  deriving DecidableEq, Repr

structure Height (Convention : Type) where
  meters : Rat
  convention : Convention
  deriving DecidableEq, Repr

inductive Unavailable where
  | missing
  | invalid
  | noFix
  | unsupported
  deriving DecidableEq, Repr

abbrev Available (Value : Type) := Except Unavailable Value

def Available.ofOption {Value : Type} (value : Option Value) (reason : Unavailable) :
    Available Value :=
  match value with
  | some reading => .ok reading
  | none => .error reason

structure PartialFix (Position PositionRef Time TimeRef : Type) where
  position : Available (Referenced Position PositionRef)
  time : Available (Referenced Time TimeRef)
  deriving Repr

/-- Acquisition can fail before there is a raw sample. Once acquired, position
and time are validated independently. The backend chooses its effect and error type. -/
structure Backend (m : Type → Type) (Error Raw Position PositionRef Time TimeRef : Type) where
  read : m (Except Error Raw)
  validate : Raw → PartialFix Position PositionRef Time TimeRef

def Backend.observe {m : Type → Type} [Functor m]
    {Error Raw Position PositionRef Time TimeRef : Type}
    (backend : Backend m Error Raw Position PositionRef Time TimeRef) :
    m (Except Error (PartialFix Position PositionRef Time TimeRef)) :=
  Except.map backend.validate <$> backend.read

/-- Each accepted field satisfies its profile's validation condition. The
conditions can express representation validity independently of any error law. -/
def Backend.Sound {m : Type → Type} {Error Raw Position PositionRef Time TimeRef : Type}
    (backend : Backend m Error Raw Position PositionRef Time TimeRef)
    (positionValid : Raw → Referenced Position PositionRef → Prop)
    (timeValid : Raw → Referenced Time TimeRef → Prop) : Prop :=
  (∀ raw position, (backend.validate raw).position = .ok position → positionValid raw position) ∧
  (∀ raw time, (backend.validate raw).time = .ok time → timeValid raw time)

/-- A probability fraction as described by the source. Approximation is kept explicit. -/
inductive Confidence where
  | unspecified
  | probability (fraction : Rat)
  | approximateProbability (fraction : Rat)
  deriving DecidableEq, Repr

inductive Extent where
  | horizontalEstimate | verticalEstimate
  | horizontalRadius | verticalHalfInterval
  deriving DecidableEq, Repr

structure AdvertisedPositionAccuracy where
  meters : Rat
  extent : Extent
  confidence : Confidence
  deriving DecidableEq, Repr

structure AdvertisedTimeAccuracy where
  seconds : Rat
  confidence : Confidence
  deriving DecidableEq, Repr

end Silmaril.Science.GNSS.Fix
