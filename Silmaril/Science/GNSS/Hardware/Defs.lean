module

public import Init.Data.Rat.Basic

/-! # Configurable pin roles, ports and electrical declarations -/

@[expose] public section

namespace Silmaril.Science.GNSS.Hardware

inductive Direction where
  | input | output | bidirectional | ground
  deriving DecidableEq, Repr

structure PinUse (Signal : Type) where
  direction : Direction
  signal : Signal
  deriving DecidableEq, Repr

structure Pin (Mode Signal : Type) where
  number : Nat
  name : String
  normal : PinUse Signal
  alternatives : List (Mode × PinUse Signal) := []
  deriving DecidableEq, Repr

/-- Lookup is partial for every function outside the selected alternatives. -/
def Pin.alternative? {Mode Signal : Type} [BEq Mode] (pin : Pin Mode Signal) (mode : Mode) :
    Option (PinUse Signal) :=
  (pin.alternatives.find? (fun entry => entry.1 == mode)).map Prod.snd

inductive Pinout where
  | modulePads
  | breakoutHeader (connector : String)
  deriving DecidableEq, Repr

inductive Parity where
  | none | even | odd
  deriving DecidableEq, Repr

structure UartFrame where
  dataBits : Nat
  parity : Parity
  stopBits : Nat
  deriving DecidableEq, Repr

structure Uart where
  tx : Nat
  rx : Nat
  defaultBaud : Nat
  defaultFrame : Option UartFrame := none
  documentedSelectableBaud : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- An exposed I²C peripheral. SCL can be held low for clock stretching. -/
structure I2cPeripheral where
  sda : Nat
  scl : Nat
  defaultAddress7Bit : Nat
  maxClockHz : Nat
  maxStretchMicroseconds : Nat
  deriving DecidableEq, Repr

structure PulseOutput where
  pin : Nat
  nominalFrequencyHz : Rat
  activeHigh : Option Bool := none
  highWidthRangeMicroseconds : Option (Nat × Nat) := none
  configurableFrequencyRangeHz : Option (Rat × Rat) := none
  deriving DecidableEq, Repr

structure MillivoltRange where
  min : Rat
  max : Rat
  deriving DecidableEq, Repr

def MillivoltRange.contains (range : MillivoltRange) (mv : Rat) : Bool :=
  decide (range.min ≤ mv ∧ mv ≤ range.max)

def MillivoltRange.encloses (outer inner : MillivoltRange) : Bool :=
  decide (outer.min ≤ inner.min ∧ inner.min ≤ inner.max ∧ inner.max ≤ outer.max)

/-- Guaranteed input thresholds and operating voltage range for a digital input. -/
structure DigitalInput where
  operating : MillivoltRange
  lowMaxMv : Rat
  highMinMv : Rat
  deriving DecidableEq, Repr

/-- Check that both supplied driver ranges fit the receiver limits.
The ranges describe voltages at the input pin. -/
def DigitalInput.accepts (input : DigitalInput) (low high : MillivoltRange) : Bool :=
  input.operating.encloses low && input.operating.encloses high &&
    decide (low.max ≤ input.lowMaxMv ∧ input.highMinMv ≤ high.min)

/-- Output level guarantees at the respective documented signed load currents. -/
structure OutputThresholds where
  lowMaxMv : Rat
  lowTestMilliamps : Int
  highMinMv : Rat
  highTestMilliamps : Int
  deriving DecidableEq, Repr

/-- Electrical data establishes only the limits or nominal levels supplied by the
profile for this role and operating point. All voltages are in millivolts. -/
inductive Electrical where
  | ground
  | supplyInput (operating : MillivoltRange)
  | nominalSupplyOutput (millivolts : Nat)
  | digitalInput (limits : DigitalInput)
  | digitalOutput (thresholds : OutputThresholds)
  | nominalDigital (logicFamiliesMv : List Nat)
  deriving DecidableEq, Repr

/-- A receiver-facing pin and port description. Mode identifies a per-pin
alternative. Operating supplies any board-specific electrical conditions.
A missing electrical declaration leaves the corresponding limits unspecified. -/
structure Profile (Mode Signal Operating : Type) where
  part : String
  pinout : Pinout
  pins : List (Pin Mode Signal)
  uart : Option Uart := none
  pulse : Option PulseOutput := none
  i2c : Option I2cPeripheral := none
  electrical : Operating → Option Mode → Nat → Option Electrical := fun _ _ _ => none

def Profile.pin? {Mode Signal Operating : Type} (value : Profile Mode Signal Operating)
    (number : Nat) : Option (Pin Mode Signal) :=
  value.pins.find? (fun pin => pin.number == number)

/-- Resolve a normal role or an explicitly selected alternative. -/
def Profile.use? {Mode Signal Operating : Type} [BEq Mode]
    (value : Profile Mode Signal Operating) (mode : Option Mode) (number : Nat) :
    Option (PinUse Signal) := do
  let pin ← value.pin? number
  match mode with
  | none => some pin.normal
  | some alternative => pin.alternative? alternative

end Silmaril.Science.GNSS.Hardware
