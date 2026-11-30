module

import Silmaril.Science.GNSS.Hardware.Profiles
import Silmaril.Science.GNSS.Platform.Defs

namespace Silmaril.Science.GNSS.Hardware

example : (MaxM10s.profile.uart.bind fun uart => MaxM10s.profile.use? none uart.rx) =
    some ⟨.input, .uartRx⟩ := by decide +kernel

example : MaxM10s.profile.use? none 4 = some ⟨.output, .timePulse⟩ ∧
    MaxM10s.profile.use? (some .startup) 4 = some ⟨.input, .safebootActiveLow⟩ ∧
    MaxM10s.profile.use? (some .antennaOpenDetect) 16 =
      some ⟨.input, .antennaOpenDetect⟩ := by decide +kernel

example : UltimateGpsV3.profile.pinout = .breakoutHeader "JP1" ∧
    (UltimateGpsV3.profile.pin? 1).map Pin.normal = some ⟨.output, .timePulse⟩ ∧
    (UltimateGpsV3.profile.pin? 2).map Pin.normal = some ⟨.input, .mainSupply⟩ ∧
    UltimateGpsV3.profile.i2c = none := by decide +kernel

-- Hypothetical host data at the pad. Check voltage ranges and switching thresholds.
example :
    let rx := MaxM10s.profile.electrical ⟨.grounded, 1800, 1800⟩ none 3 |>.bind fun
      | .digitalInput limits => some limits
      | _ => none
    rx.map (·.accepts ⟨0, 400⟩ ⟨1400, 1800⟩) = some true ∧
    rx.map (·.accepts ⟨0, 400⟩ ⟨1200, 1800⟩) = some false ∧
    rx.map (·.accepts ⟨0, 400⟩ ⟨3000, 3300⟩) = some false := by decide +kernel

example : (MaxM10s.uartRxLimits? .openPin 3000 3300).isNone = true ∧
    UltimateGpsV3.profile.electrical () none 2 = some (.supplyInput ⟨3000, 5000⟩) ∧
    UltimateGpsV3.profile.electrical () none 5 = some (.nominalDigital [3300]) := by decide +kernel

example (_pps : PulseOutput) : True := by
  fail_if_success have _reading : Platform.EpochReading .gpsd := _pps
  trivial

end Silmaril.Science.GNSS.Hardware
