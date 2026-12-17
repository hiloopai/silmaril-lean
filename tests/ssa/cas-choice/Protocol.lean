module

import Silmaril.SSA.CASChoice.Thms
import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Thms

/-! The family is an annotation of the operation rule. It is absent
from the machine arguments. Here the code `.counter` denotes the
literal empty protocol on *every* value, including names. -/

open SSA SSA.Nom SSA.RAV SSA.RAV.Atomic.Counting SSA.CASChoice
open scoped SSA.ProdAlg
open SSA.Designated.RAV.Atomic (allocAtSpec iThr iapp_precise)
variable {A : Type} [DecidableEq A] [Infinite A]

private def emptyApp : IFam A → Val A → IFml A := fun _ _ => .emp

example : (allocAtSpec (iThr A) emptyApp (fun _ _ _ => rfl)).side .counter :=
  fun _ => iapp_precise .counter (.num 0)

-- The two readings agree at every value put by the closed source.
example (n : ℕ) : emptyApp (IFam.counter : IFam A) (.num n) = iapp .counter (.num n) :=
  (iapp_counter n).symm

example (V : RA.View A) (m : Mem A) :
    outR (machine A) (numberPool A, Views.init V) m = outR (machine A) (pickPool A, Views.init V) m :=
  number_eq_pick V m

example (M : Machine A (Atomic.gsigW A (IFam A)) (Atomic.StW A (IFam A))) :
    ¬ Nonempty (Over M (Mem A)) :=
  no_over IFam.counter M
