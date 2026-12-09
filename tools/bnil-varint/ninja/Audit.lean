module

import Lean
import NinjaSound

open Lean Silmaril.Machine.BNIL.Ninja BnilVarint

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``slot_spec, ``freshLoad_spec, ``exec_iff, ``outcomes_sound, ``exec_sound, ``execs_sound,
      ``checkedImport_spec, ``checkedImport_run, ``checkedImport_sound, ``checkedImport_targets] do
    let used ← collectAxioms decl
    logInfo m!"{decl} depends on {used}"
    for name in used do
      unless allowed.contains name do
        throwError "{decl} depends on disallowed axiom {name}"
