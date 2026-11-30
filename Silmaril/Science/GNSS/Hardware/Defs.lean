module

public import Init.Data.Rat.Basic

/-! # Pin interfaces for two civil GNSS receivers

Profiles cover MAX-M10S-00B-01 module pads and the Adafruit Ultimate GPS v3
PA6H breakout header. Source revisions and operating conditions are in
`docs/projects/gnss-platform-interfaces.md`.
-/

@[expose] public section

namespace Silmaril.Science.GNSS.Hardware

inductive Direction where
  | input | output | bidirectional | ground
  deriving DecidableEq, Repr

inductive Signal where
  | ground | mainSupply | ioSupply | backupSupply | regulatedSupply | rfSupply | rfInput
  | uartTx | uartRx | i2cData | i2cClock | timePulse | fixIndicator
  | externalInterrupt | lnaEnable | ioVoltageSelect | enable | resetActiveLow
  | safebootActiveLow | safebootSharedOutput
  | antennaShortDetect | antennaOpenDetect | antennaSupplySwitch
  deriving DecidableEq, Repr

structure PinUse where
  direction : Direction
  signal : Signal
  deriving DecidableEq, Repr

inductive PinMode where
  | startup | antennaShortDetect | antennaOpenDetect | antennaSupplySwitch
  deriving DecidableEq, Repr

structure Pin where
  number : Nat
  name : String
  normal : PinUse
  alternatives : List (PinMode × PinUse) := []
  deriving DecidableEq, Repr

/-- Lookup is partial for every function outside the selected alternatives. -/
def Pin.alternative? (pin : Pin) (mode : PinMode) : Option PinUse :=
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

structure Profile where
  part : String
  pinout : Pinout
  pins : List Pin
  uart : Uart
  pulse : PulseOutput
  i2c : Option I2cPeripheral := none

def Profile.pin? (value : Profile) (number : Nat) : Option Pin :=
  value.pins.find? (fun pin => pin.number == number)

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

namespace MaxM10s

inductive VioSelect where
  | grounded | openPin
  deriving DecidableEq, Repr

def profile : Profile :=
  let antennaDetect : List (PinMode × PinUse) :=
    [(.antennaShortDetect, ⟨.input, .antennaShortDetect⟩),
     (.antennaOpenDetect, ⟨.input, .antennaOpenDetect⟩)]
  {
    part := "MAX-M10S-00B-01"
    pinout := .modulePads
    pins := [
      ⟨1, "GND", ⟨.ground, .ground⟩, []⟩,
      ⟨2, "TXD", ⟨.output, .uartTx⟩, antennaDetect⟩,
      ⟨3, "RXD", ⟨.input, .uartRx⟩, antennaDetect⟩,
      ⟨4, "TIMEPULSE", ⟨.output, .timePulse⟩, [(.startup, ⟨.input, .safebootActiveLow⟩)]⟩,
      ⟨5, "EXTINT", ⟨.input, .externalInterrupt⟩,
        [(.antennaSupplySwitch, ⟨.output, .antennaSupplySwitch⟩)]⟩,
      ⟨6, "V_BCKP", ⟨.input, .backupSupply⟩, []⟩,
      ⟨7, "V_IO", ⟨.input, .ioSupply⟩, []⟩,
      ⟨8, "VCC", ⟨.input, .mainSupply⟩, []⟩,
      ⟨9, "RESET_N", ⟨.input, .resetActiveLow⟩, []⟩,
      ⟨10, "GND", ⟨.ground, .ground⟩, []⟩,
      ⟨11, "RF_IN", ⟨.input, .rfInput⟩, []⟩,
      ⟨12, "GND", ⟨.ground, .ground⟩, []⟩,
      ⟨13, "LNA_EN", ⟨.output, .lnaEnable⟩, []⟩,
      ⟨14, "VCC_RF", ⟨.output, .rfSupply⟩, []⟩,
      ⟨15, "VIO_SEL", ⟨.input, .ioVoltageSelect⟩, []⟩,
      ⟨16, "SDA", ⟨.bidirectional, .i2cData⟩, antennaDetect⟩,
      ⟨17, "SCL", ⟨.input, .i2cClock⟩, antennaDetect⟩,
      ⟨18, "SAFEBOOT_N", ⟨.output, .safebootSharedOutput⟩,
        [(.startup, ⟨.input, .safebootActiveLow⟩)]⟩
    ]
    uart := ⟨2, 3, 9600, some ⟨8, .none, 1⟩,
      some [9600, 19200, 38400, 57600, 115200, 230400, 460800, 921600]⟩
    pulse := { pin := 4, nominalFrequencyHz := 1, configurableFrequencyRangeHz := some (1/4, 10000000) }
    i2c := some ⟨16, 17, 0x42, 400000, 20000⟩
  }

def mainSupplyMv : MillivoltRange := ⟨1760, 3600⟩

def backupSupplyMv : MillivoltRange := ⟨1650, 3600⟩

def safebootSeriesOhms : Nat := 1000

def ioSupplyMv (select : VioSelect) : MillivoltRange :=
  match select with
  | .grounded => ⟨1760, 1980⟩
  | .openPin => ⟨2700, 3600⟩

/-- Steady-state normal-operation rail check from data sheet table 13. -/
def suppliesInRange (select : VioSelect) (vccMv vioMv : Rat) : Bool :=
  mainSupplyMv.contains vccMv && (ioSupplyMv select).contains vioMv && decide (vioMv ≤ vccMv)

def uartRxLimits? (select : VioSelect) (vccMv vioMv : Rat) : Option DigitalInput :=
  if suppliesInRange select vccMv vioMv then some ⟨⟨0, vioMv⟩, 630, 68 * vioMv / 100⟩
  else none

def uartTxThresholds? (select : VioSelect) (vccMv vioMv : Rat) : Option OutputThresholds :=
  if suppliesInRange select vccMv vioMv then some ⟨400, -2, vioMv - 400, 2⟩ else none

end MaxM10s

namespace UltimateGpsV3

def profile : Profile where
  part := "Adafruit Ultimate GPS v3 (746), FGPMMOPA6H"
  pinout := .breakoutHeader "JP1"
  pins := [
    ⟨1, "PPS", ⟨.output, .timePulse⟩, []⟩,
    ⟨2, "VIN", ⟨.input, .mainSupply⟩, []⟩,
    ⟨3, "GND", ⟨.ground, .ground⟩, []⟩,
    ⟨4, "RX", ⟨.input, .uartRx⟩, []⟩,
    ⟨5, "TX", ⟨.output, .uartTx⟩, []⟩,
    ⟨6, "FIX", ⟨.output, .fixIndicator⟩, []⟩,
    ⟨7, "VBAT", ⟨.input, .backupSupply⟩, []⟩,
    ⟨8, "EN", ⟨.input, .enable⟩, []⟩,
    ⟨9, "3.3V", ⟨.output, .regulatedSupply⟩, []⟩
  ]
  uart := { tx := 5, rx := 4, defaultBaud := 9600 }
  pulse := {
    pin := 1
    nominalFrequencyHz := 1
    activeHigh := some true
    highWidthRangeMicroseconds := some (50000, 100000)
  }

def vinMv : MillivoltRange := ⟨3000, 5000⟩

def regulatedOutputNominalMv : Nat := 3300

/-- The guide gives nominal logic families for the level-shifted input. -/
def uartRxLogicNominalsMv : List Nat := [3300, 5000]

def uartTxLogicNominalMv : Nat := 3300

end UltimateGpsV3

end Silmaril.Science.GNSS.Hardware
