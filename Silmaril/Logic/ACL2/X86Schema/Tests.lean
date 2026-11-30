module

import Silmaril.Logic.ACL2.X86Schema.Thms
import Lean

namespace Silmaril.Logic.ACL2.X86Schema.Tests

open Standard
open Object

example : Source.appViewPredicate (integer 0) = nil := by decide +kernel

example : Source.appViewRead (ofList [.integer 9, .nil, .nil, .nil, .truth]) = truth := by
  decide +kernel

example : Source.appViewWrite truth nil = ofList [.nil, .nil, .nil, .nil, .truth] := by
  decide +kernel

run_elab do
  let env ← Lean.getEnv
  let modules := #[`Silmaril.Logic.ACL2.X86Schema.Source,
    `Silmaril.Logic.ACL2.X86Schema.Thms,
    `Silmaril.Logic.ACL2.Standard.FixedLayout.Schema.Defs,
    `Silmaril.Logic.ACL2.Standard.FixedLayout.Schema.Thms]
  let indices ← modules.mapM fun name => do
    let some index := env.getModuleIdx? name | throwError "Missing audited module {name}"
    pure index
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if (env.getModuleIdxFor? name).any indices.contains then
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unapproved axiom {axiomName}"
      count := count + 1
  if count == 0 then throwError "No X86 schema declarations audited"
  Lean.logInfo m!"Logical X86 schema: audited {count} declarations against the three-axiom ceiling"

end Silmaril.Logic.ACL2.X86Schema.Tests
