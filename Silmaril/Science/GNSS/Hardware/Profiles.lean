module

public import Silmaril.Science.GNSS.Hardware.Defs

/-! # MAX-M10S-00B-01 module pads and Adafruit Ultimate GPS v3 PA6H header

Source revisions and operating conditions are in `docs/projects/numerics/gnss-platform-interfaces.md`.
-/

@[expose] public section

namespace Silmaril.Science.GNSS.Hardware

inductive Signal where
  | ground | mainSupply | ioSupply | backupSupply | regulatedSupply | rfSupply | rfInput
  | uartTx | uartRx | i2cData | i2cClock | timePulse | fixIndicator
  | externalInterrupt | lnaEnable | ioVoltageSelect | enable | resetActiveLow
  | safebootActiveLow | safebootSharedOutput
  | antennaShortDetect | antennaOpenDetect | antennaSupplySwitch
  deriving DecidableEq, Repr

inductive PinMode where
  | startup | antennaShortDetect | antennaOpenDetect | antennaSupplySwitch
  deriving DecidableEq, Repr

namespace MaxM10s

inductive VioSelect where
  | grounded | openPin
  deriving DecidableEq, Repr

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

structure Rails where
  select : VioSelect
  vccMv : Rat
  vioMv : Rat

def electrical (rails : Rails) (mode : Option PinMode) (pin : Nat) : Option Electrical := do
  guard mode.isNone
  match pin with
  | 1 | 10 | 12 => some .ground
  | 2 => (uartTxThresholds? rails.select rails.vccMv rails.vioMv).map .digitalOutput
  | 3 => (uartRxLimits? rails.select rails.vccMv rails.vioMv).map .digitalInput
  | 6 => some (.supplyInput backupSupplyMv)
  | 7 => if suppliesInRange rails.select rails.vccMv rails.vioMv then
      some (.supplyInput ⟨(ioSupplyMv rails.select).min, min rails.vccMv
        (ioSupplyMv rails.select).max⟩) else none
  | 8 => some (.supplyInput mainSupplyMv)
  | _ => none

def profile : Profile PinMode Signal Rails :=
  let antennaDetect : List (PinMode × PinUse Signal) :=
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
    uart := some ⟨2, 3, 9600, some ⟨8, .none, 1⟩,
      some [9600, 19200, 38400, 57600, 115200, 230400, 460800, 921600]⟩
    pulse := some {
      pin := 4
      nominalFrequencyHz := 1
      configurableFrequencyRangeHz := some (1 / 4, 10000000)
    }
    i2c := some ⟨16, 17, 0x42, 400000, 20000⟩
    electrical := electrical
  }

end MaxM10s

namespace UltimateGpsV3

def vinMv : MillivoltRange := ⟨3000, 5000⟩

def regulatedOutputNominalMv : Nat := 3300

/-- The guide gives nominal logic families for the level-shifted input. -/
def uartRxLogicNominalsMv : List Nat := [3300, 5000]

def uartTxLogicNominalMv : Nat := 3300

def electrical (mode : Option PinMode) (pin : Nat) : Option Electrical := do
  guard mode.isNone
  match pin with
  | 2 => some (.supplyInput vinMv)
  | 3 => some .ground
  | 4 => some (.nominalDigital uartRxLogicNominalsMv)
  | 5 => some (.nominalDigital [uartTxLogicNominalMv])
  | 9 => some (.nominalSupplyOutput regulatedOutputNominalMv)
  | _ => none

def profile : Profile PinMode Signal Unit where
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
  uart := some { tx := 5, rx := 4, defaultBaud := 9600 }
  pulse := some {
    pin := 1
    nominalFrequencyHz := 1
    activeHigh := some true
    highWidthRangeMicroseconds := some (50000, 100000)
  }
  electrical := fun () => electrical

end UltimateGpsV3

end Silmaril.Science.GNSS.Hardware
