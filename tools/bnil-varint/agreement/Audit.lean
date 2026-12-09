module

import Lean
import Silmaril.Machine.BNIL.Agreement.Thms

open Lean Silmaril.Machine.BNIL.Agreement

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``length_eq, ``put_eq, ``put_tail, ``calls, ``covered, ``fixture_calls, ``linked_slots] do
    let used ← collectAxioms decl
    logInfo m!"{decl} depends on {used}"
    for name in used do
      unless allowed.contains name do
        throwError "{decl} depends on disallowed axiom {name}"
