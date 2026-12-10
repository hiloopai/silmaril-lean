module
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs

namespace Silmaril.Logic.Lem.Pattern.Linker.Examples.Proofs

open Elaboration
private theorem replay {ss : Sources} {fs : List Surface.File} (hp : parseSources ss = .ok fs) :
    (run ss).toOption =
    ((linkFilesWith _ _ (adapter .hol .unit).hooks fs).toOption.map fun d =>
       d.claims.map fun c => (c.key, c.run)) := by
  unfold run linkSourcesWith
  split <;> rename_i h
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
    cases linkFilesWith _ _ (adapter .hol .unit).hooks fs <;> rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
public theorem pairMatch_eq : (run pairMatch).toOption = some [(["A", "p"], true)] := by
  have hp : parseSources pairMatch = parseSources pairMatch := rfl
  conv at hp => rhs; cbv
  rw [replay hp]
  decide +kernel

end Silmaril.Logic.Lem.Pattern.Linker.Examples.Proofs
