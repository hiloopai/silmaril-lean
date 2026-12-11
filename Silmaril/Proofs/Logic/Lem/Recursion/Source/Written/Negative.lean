module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Loop
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Loop

namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop.Proofs
open Core

private theorem rejected_of {fs s} (ok : Eligible s)
    (hp : parsed negative = .ok fs)
    (hs : prepare fs = some (s, decl (span 29 78) .all [src], {values := ["loop"]}))
    (no : (Source.check start s .hol 100 (decl (span 29 78) .all [src])).isOk = false) :
    Rejected := by
  let _ := start.types
  refine ⟨fs, s, hp, hs, ok, no, jobs (rows s ok) (List.mem_singleton_self _), diverges start.runtime, ?_⟩
  rintro ⟨N, old, eq⟩
  exact impossible N ((equations_iff (rows s ok) (old.symm ▸ start.dataLaw rfl)
    (old.symm ▸ start.listsLaw rfl) s.visible).mp eq)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
public theorem rejected : Rejected := by
  have hp : parsed negative = parsed negative := rfl
  conv at hp => rhs; cbv
  refine rejected_of ?_ hp rfl ?_ <;> decide +kernel

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples.Loop.Proofs
