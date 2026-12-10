module

public import Mathlib.Data.EReal.Basic
public import Silmaril.Numeric.Exact.Defs

/-! Point interpretations and set-valued observations of numeric formats. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

/-- The two endpoints are negative and positive infinity. -/
abbrev Extended (α : Type*) := WithBot (WithTop α)

def Extended.finite {α : Type*} (x : α) : Extended α :=
  WithBot.some (WithTop.some x)

def Extended.map {α β : Type*} (f : α → β) : Extended α → Extended β :=
  WithBot.map (WithTop.map f)

/-- One unordered observation. NaN sign, signaling state and payload are forgotten. -/
inductive WithNaN (α : Type*) where
  | num (x : α)
  | nan
  deriving DecidableEq

def WithNaN.map {α β : Type*} (f : α → β) : WithNaN α → WithNaN β
  | .num x => .num (f x)
  | .nan => .nan

instance {α : Type*} [Bot α] : Bot (WithNaN α) := ⟨.num ⊥⟩
instance {α : Type*} [Top α] : Top (WithNaN α) := ⟨.num ⊤⟩

abbrev General (α : Type*) := WithNaN (Extended α)
abbrev Value := WithNaN EReal

def Value.finite (x : ℝ) : Value := .num x
def Value.negInf : Value := .num (⊥ : Extended ℝ)
def Value.posInf : Value := .num (⊤ : Extended ℝ)

/-- The represented real. An encoding may have several representatives of the same value. -/
class RealView (α : Type*) where
  toReal : α → ℝ

class ExtendedView (α : Type*) where
  toExtended : α → EReal

class GeneralView (α : Type*) where
  toValue : α → Value

export RealView (toReal)
export ExtendedView (toExtended)
export GeneralView (toValue)

variable {α β κ : Type*}

instance [RealView α] : ExtendedView α := ⟨fun x => toReal x⟩
instance [ExtendedView α] : GeneralView α := ⟨fun x => .num (toExtended x)⟩

instance : RealView ℝ := ⟨id⟩
instance : RealView ℚ := ⟨fun x => x⟩
instance : RealView Exact.Decimal := ⟨Exact.Decimal.toReal⟩
instance : RealView Dyadic := ⟨Dyadic.toReal⟩
instance : ExtendedView EReal := ⟨id⟩

instance [RealView α] : ExtendedView (Extended α) := ⟨Extended.map toReal⟩
instance [ExtendedView α] : GeneralView (WithNaN α) := ⟨WithNaN.map toExtended⟩

/-- Exact views refine a fixed interpretation. The target carrier is an input to instance search. -/
class ExactView (α κ : Type*) [RealView α] [RealView κ] where
  toExact : α → κ
  coherent : ∀ x, toReal (toExact x) = toReal x

class ExtendedExactView (α κ : Type*) [ExtendedView α] [RealView κ] where
  toExtendedExact : α → Extended κ
  coherent : ∀ x, toExtended (toExtendedExact x) = toExtended x

class GeneralExactView (α κ : Type*) [GeneralView α] [RealView κ] where
  toGeneralExact : α → General κ
  coherent : ∀ x, toValue (toGeneralExact x) = toValue x

export ExactView (toExact)
export ExtendedExactView (toExtendedExact)
export GeneralExactView (toGeneralExact)

instance [RealView α] [RealView κ] [ExactView α κ] : ExtendedExactView α κ where
  toExtendedExact x := Extended.finite (toExact x)
  coherent x := congrArg Real.toEReal (ExactView.coherent (κ := κ) x)

instance [ExtendedView α] [RealView κ] [ExtendedExactView α κ] : GeneralExactView α κ where
  toGeneralExact x := .num (toExtendedExact x)
  coherent x := congrArg WithNaN.num (ExtendedExactView.coherent (κ := κ) x)

instance [RealView κ] : ExactView κ κ := ⟨id, fun _ => rfl⟩
instance : ExactView Exact.Decimal ℚ := ⟨Exact.Decimal.toRat, fun _ => rfl⟩
instance : ExactView Dyadic ℚ := ⟨Dyadic.toRat, fun _ => rfl⟩
instance : ExactView Dyadic Exact.Decimal := ⟨Exact.Dyadic.toDecimal, fun _ => rfl⟩

instance [RealView α] [RealView κ] [ExactView α κ] :
    ExtendedExactView (Extended α) κ where
  toExtendedExact := Extended.map toExact
  coherent x := by
    rcases x with _ | (_ | x)
    · rfl
    · rfl
    · exact congrArg Real.toEReal (ExactView.coherent (κ := κ) x)

instance [ExtendedView α] [RealView κ] [ExtendedExactView α κ] :
    GeneralExactView (WithNaN α) κ where
  toGeneralExact := WithNaN.map toExtendedExact
  coherent x := by
    cases x with
    | nan => rfl
    | num e => exact congrArg WithNaN.num (ExtendedExactView.coherent (κ := κ) e)

def IsNaN [GeneralView α] (x : α) : Prop := toValue x = .nan
def IsFinite [GeneralView α] (x : α) : Prop := ∃ r, toValue x = Value.finite r

/-- A designated encoding of NaN. Other encodings may have the same observation. -/
class StandardNaN (α : Type*) [GeneralView α] where
  nan : α
  isNaN_nan : IsNaN nan

export StandardNaN (nan)

instance [ExtendedView α] : StandardNaN (WithNaN α) := ⟨.nan, rfl⟩

/-- Both arguments must be numeric, even for equality. -/
def Value.ordered (R : EReal → EReal → Prop) : Value → Value → Prop
  | .num a, .num b => R a b
  | _, _ => False

def OrderedEq [GeneralView α] [GeneralView β] (x : α) (y : β) : Prop :=
  Value.ordered (· = ·) (toValue x) (toValue y)

def OrderedLT [GeneralView α] [GeneralView β] (x : α) (y : β) : Prop :=
  Value.ordered (· < ·) (toValue x) (toValue y)

def OrderedLE [GeneralView α] [GeneralView β] (x : α) (y : β) : Prop :=
  Value.ordered (· ≤ ·) (toValue x) (toValue y)

/-- Membership in the image, including any representable special values. -/
def Representable (α : Type*) [GeneralView α] (v : Value) : Prop :=
  v ∈ Set.range (toValue (α := α))

/-- A set of possible observations, with no implicit convexity or finiteness assumption. -/
class Enclosure (α : Type*) where
  enclose : α → Set Value

export Enclosure (enclose)

instance [GeneralView α] : Enclosure α := ⟨fun x => {toValue x}⟩
instance : Enclosure (Set Value) := ⟨id⟩

def IsPoint [Enclosure α] (x : α) : Prop := ∃ v, enclose x = {v}

/-- Extraction requires a proof that the entire enclosure is a singleton. -/
noncomputable def point [Enclosure α] (x : α) (h : IsPoint x) : Value :=
  Classical.choose h

end Silmaril.Numeric.Approx
