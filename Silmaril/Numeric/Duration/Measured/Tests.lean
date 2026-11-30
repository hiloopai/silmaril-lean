module

import Silmaril.Numeric.Duration.Measured.Thms

namespace Silmaril.Numeric.Duration.Measured

open Fixed (Value)

private def clock : Clock := ⟨"counter", 0, .ofUnit .nanosecond, .ofUnit .microsecond⟩
private def otherClock : Clock := { clock with instanceId := 1 }
private def origin : Origin clock := ⟨0⟩
private def reset : Origin clock := ⟨1⟩
private def otherOrigin : Origin otherClock := ⟨0⟩
private def start : Reading clock origin := ⟨100, 2, 3⟩
private def middle : Reading clock origin := ⟨150, 8, 10⟩
private def stop : Reading clock origin := ⟨204, 5, 6⟩

example : start.elapsed stop = ⟨96, 112, by decide⟩ := by decide +kernel
example : (start.elapsed middle).add (middle.elapsed stop) = ⟨78, 130, by decide⟩ := by decide +kernel
example : (start.elapsed stop).Contains 100 :=
  Reading.elapsed_contains (a := 101) (b := 201) (by decide +kernel) (by decide +kernel)

example : (start.reportElapsed stop (.ofUnit .microsecond) (.unbounded .signed) .floor).map
    Value.ticks = .ok 0 := rfl

example (_differentReset : Reading clock reset) (_differentInstance : Reading otherClock otherOrigin) :
    True := by
  fail_if_success have _ := start.elapsed _differentReset
  fail_if_success have _ := start.elapsed _differentInstance
  fail_if_success have _ := start.possible.subtract _differentReset.possible
  trivial

end Silmaril.Numeric.Duration.Measured
