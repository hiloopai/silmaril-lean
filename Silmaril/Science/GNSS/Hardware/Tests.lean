module

import Silmaril.Science.GNSS.Hardware.Defs
import Silmaril.Science.GNSS.Platform.Defs

namespace Silmaril.Science.GNSS.Hardware

example : (MaxM10s.profile.pin? MaxM10s.profile.uart.rx).map Pin.normal =
    some ⟨.input, .uartRx⟩ := by decide +kernel

example : (MaxM10s.profile.pin? 4).map Pin.normal = some ⟨.output, .timePulse⟩ ∧
    (MaxM10s.profile.pin? 4).bind (·.alternative? .startup) = some ⟨.input, .safebootActiveLow⟩ ∧
    (MaxM10s.profile.pin? 16).bind (·.alternative? .antennaOpenDetect) =
      some ⟨.input, .antennaOpenDetect⟩ := by decide +kernel

example : UltimateGpsV3.profile.pinout = .breakoutHeader "JP1" ∧
    (UltimateGpsV3.profile.pin? 1).map Pin.normal = some ⟨.output, .timePulse⟩ ∧
    (UltimateGpsV3.profile.pin? 2).map Pin.normal = some ⟨.input, .mainSupply⟩ ∧
    UltimateGpsV3.profile.i2c = none := by decide +kernel

-- Hypothetical host data at the pad. Check voltage ranges and switching thresholds.
example :
    let rx := MaxM10s.uartRxLimits? .grounded 1800 1800
    rx.map (·.accepts ⟨0, 400⟩ ⟨1400, 1800⟩) = some true ∧
    rx.map (·.accepts ⟨0, 400⟩ ⟨1200, 1800⟩) = some false ∧
    rx.map (·.accepts ⟨0, 400⟩ ⟨3000, 3300⟩) = some false := by decide +kernel

example : (MaxM10s.uartRxLimits? .openPin 3000 3300).isNone = true ∧
    UltimateGpsV3.vinMv.contains 5000 = true ∧
    UltimateGpsV3.uartTxLogicNominalMv = 3300 := by decide +kernel

example (_pps : PulseOutput) : True := by
  fail_if_success have _reading : Platform.EpochReading .gpsd := _pps
  trivial

end Silmaril.Science.GNSS.Hardware
