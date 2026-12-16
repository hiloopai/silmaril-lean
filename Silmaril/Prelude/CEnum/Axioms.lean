module

import all Silmaril.Prelude.CEnum.Examples
import all Silmaril.Prelude.CEnum.Diagnostics
import all Silmaril.Prelude.CEnum.Finite.Tests
import all Silmaril.Prelude.CEnum.Reflection.Tests
import all Silmaril.Prelude.CEnum.Reflection.Pointer
import all Silmaril.Prelude.CEnum.Reflection.Shape
import all Silmaril.Prelude.CEnum.Equiv
import all Silmaril.Prelude.CEnum.LayoutRepTests
import all Silmaril.Prelude.CEnum.LayoutRep
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Check the executable interfaces, theorems and generated instances. -/

namespace Silmaril.CEnum.Diagnostics

-- Check the imported environment as well as the defining module. The
-- original public types survive, but no generated declarations should.
example : T := T.a.b
example : Late := Late.b
#check_failure T.instCEnum
#check_failure T.instCoeCode
#check_failure T.instHasType
#check_failure Late.Tag
#check_failure Late.Tag.instCEnum
#check_failure Late.instCEnum
#check_failure Conflict.Tag
#check_failure Conflict.Tag.instOrdinal
#check_failure Conflict.instCEnum
#check_failure Conflict.instCoeTag
example : Nat := Conflict.instOrdinal

example : True := by
  fail_if_success have _ : CEnum T := inferInstance
  fail_if_success have _ : CEnum Late := inferInstance
  trivial

end Silmaril.CEnum.Diagnostics

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := [`Silmaril.Prelude.CEnum.Defs, `Silmaril.Prelude.CEnum.Flags,
    `Silmaril.Prelude.CEnum.Finite.Defs, `Silmaril.Prelude.CEnum.Finite.Thms,
    `Silmaril.Prelude.CEnum.Finite.Family, `Silmaril.Prelude.CEnum.Finite.Slots,
    `Silmaril.Prelude.CEnum.Finite.Tests, `Silmaril.Proofs.Prelude.CEnum.Finite,
    `Silmaril.Prelude.CEnum.Thms, `Silmaril.Prelude.CEnum.Equiv, `Silmaril.Prelude.CEnum.Examples,
    `Silmaril.Prelude.CEnum.LayoutRep, `Silmaril.Prelude.CEnum.LayoutRepTests,
    `Silmaril.Prelude.CEnum.Reflection.Defs, `Silmaril.Prelude.CEnum.Reflection.Thms,
    `Silmaril.Prelude.CEnum.Reflection.Shape, `Silmaril.Prelude.CEnum.Reflection.Pointer,
    `Silmaril.Prelude.CEnum.Reflection.Tests, `Silmaril.Prelude.CEnum.Diagnostics]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless owners.contains env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} transitively uses {ax}"
    checked := checked + 1
  if checked == 0 then throwError "No C enum declarations found"
  logInfo m!"Checked transitive axioms of {checked} C enum declarations"
