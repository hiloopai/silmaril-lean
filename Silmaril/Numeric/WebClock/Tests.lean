module

import Silmaril.Numeric.WebClock.Thms
meta import Silmaril.Numeric.WebClock.Defs

open Silmaril.Numeric.WebClock
open Silmaril.Numeric.Ieee754 (F64)

private def normal : Coarsening false := .floor ⟨100000, by decide⟩ (by decide)
private def isolated : Coarsening true := .floor ⟨5000, by decide⟩ (by decide)

private def first : PerformanceContext := ⟨⟨1, 2⟩, 3, ⟨1000000⟩, ⟨-1000000000⟩, false⟩
private def second : PerformanceContext := { first with global := 4, timeOrigin := ⟨1100000⟩ }
private def restarted : PerformanceContext :=
  ⟨⟨2, 2⟩, 3, ⟨1000000⟩, ⟨-1000000000⟩, false⟩

#guard (estimateEpoch normal (⟨1000051⟩ : Moment first.clock) ⟨1001000000⟩).nanos =
  -1000000000
#guard (now first normal ⟨1099999⟩).nanos = 0
#guard (now first normal ⟨1100000⟩).nanos = 100000
#guard (isolated.apply (⟨1009999⟩ : Moment first.clock)).nanos = 1005000
#guard (isolated.apply (⟨-1⟩ : Moment first.clock)).nanos = -5000
#guard (timeOrigin first).toMilliseconds.toOption.bind F64.toRat? = some 1001
#guard (now first normal ⟨1500000⟩).toMilliseconds.toOption.bind F64.toRat? = some (1/2)

#guard (now first normal ⟨1299999⟩).delta? (now first normal ⟨1300000⟩) = some 100000
#guard (now first normal ⟨1300000⟩).delta? (now second normal ⟨1300000⟩) = none
#guard (timeOrigin first).delta? (timeOrigin restarted) = none
#guard (rebase? second (now first normal ⟨1300000⟩)).isNone
#guard rebase? first (now first normal ⟨1300000⟩) =
  rebase? second (now second normal ⟨1300000⟩)

#guard (dateNow ⟨8640000000000000⟩).toOption.bind F64.toRat? = some 8640000000000000
#guard (dateNow ⟨-8640000000000000⟩).toOption.bind F64.toRat? = some (-8640000000000000)
#guard (dateNow ⟨8640000000000001⟩).toOption.isNone
#guard (dateNow ⟨-8640000000000001⟩).toOption.isNone
#guard (dateNow ⟨999⟩).toOption.bind F64.toRat? = some 999
#guard (dateNow ⟨998⟩).toOption.bind F64.toRat? = some 998
-- The wall sample can step backwards while this context's elapsed reading advances.
#guard (now first normal ⟨1200000⟩).nanos < (now first normal ⟨1300000⟩).nanos
#guard (dateNow ⟨999⟩).toOption.bind F64.toRat? ≠ (timeOrigin first).toMilliseconds.toOption.bind F64.toRat?
