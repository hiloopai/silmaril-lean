module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Kernel replay of a nested type-only import from original file texts -/

namespace Silmaril.Logic.Lem.Elaboration.Unavailable.Kernel

private def sources : Sources := [
  ("a.lem", "module M = struct val f : bool declare hol target_rep function f = end"),
  ("b.lem", "open import A declare ascii_rep function M.f = `u`")]

private def checkFiles (fs : List Surface.File) : Bool := Id.run do
  let .ok b := linkFilesWith _ _ (adapter .hol Core.TypeModel.unit).hooks fs | return false
  let some e := b.exports.lookup "B" | return false
  let k := ["A", "M", "f"]
  return e.exports.values.lookup "u" == some k &&
    decide (e.exports.unavailable k = some ⟨0, .bool⟩) && b.world.vacant k

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Only parsing uses propositional reduction. Import resolution,
planning, declaration checking and both lookup channels reduce in the kernel. -/
private theorem imported : (parseSources sources).toOption.any checkFiles := by
  conv => lhs; arg 2; cbv
  decide +kernel

end Silmaril.Logic.Lem.Elaboration.Unavailable.Kernel
