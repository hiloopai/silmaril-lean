module

public import Inputbool
public import Inputbasic_classes
public import Inputnum
public import Inputfunction
public import Inputtuple
public import Inputmaybe
public import Inputlist
public import Silmaril.Logic.Lem.Shallow.Checkpoint.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

open Silmaril.Logic.Lem Shallow Elaboration

namespace LibraryInputs
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

@[expose] public section
def common := cert_bool.append cert_basic_classes
def numbers := common.append cert_num
def lists := numbers.append (cert_function.append (cert_tuple.append (cert_maybe.append cert_list)))

-- Certify the actual priority schedule from the located file names and
-- imports. Backend theory imports are still present in the original ASTs.
private theorem step {f : Surface.File} {fs seen}
    (valid : (moduleName f).isSome) (fresh : (moduleName f).getD "" ∉ seen)
    (deps : ∀ x ∈ dependencies f, x ∈ seen)
    (tail : Ordered ((moduleName f).getD "" :: seen) fs) : Ordered seen (f :: fs) :=
  .cons (by cases h : moduleName f <;> simp_all) fresh deps tail

theorem num_schedule : Scheduling.Schedule [] numbers.val numbers.val := by
  apply Scheduling.Schedule.of_ordered
  repeat' first | exact .nil | apply step | decide +kernel

theorem list_schedule : Scheduling.Schedule [] lists.val lists.val := by
  apply Scheduling.Schedule.of_ordered
  repeat' first | exact .nil | apply step | decide +kernel

run_elab do
  for name in [``lists, ``num_schedule, ``list_schedule] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax}"
end
end LibraryInputs
