module

import Silmaril.Logic.Lem.Datatype.Source.Refutations.Defs
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Kernel checks on the two isolated groups and nearby controls

From rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
tests/backends/coq_backend_skips.lem:3–6 and coq_test.lem:61–64.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Datatype.Source.BackendTests
open scoped Shallow
set_option maxRecDepth 30000

private def checked {ss} (src : Shallow.Parsed ss) : Bool :=
  match src.val.head?.bind (·.decls.getLast?) with
  | some ⟨_, .types [c]⟩ => (arrow? ["Coq_backend_skips"] .initial c).isSome
  | some ⟨_, .types [x, y]⟩ => (mutual? ["Coq_test"] .initial x y).isSome
  | _ => false

example : checked (lem_files% ["coq_backend_skips.lem" =>
  "type C = C1 of unit | C2 of bool | C3 of (C -> C)"]) := by decide +kernel
example : checked (lem_files% ["coq_test.lem" =>
  "type x 'a = | N of y 'a and y 'a = | O of x 'a"]) := by decide +kernel

example : ¬checked (lem_files% ["coq_backend_skips.lem" =>
  "type C = C1 of unit | C2 of bool | C3 of C"]) := by decide +kernel
example : ¬checked (lem_files% ["coq_backend_skips.lem" =>
  "type C = C1 of unit | C2 of nat | C3 of (C -> C)"]) := by decide +kernel
example : ¬checked (lem_files% ["coq_test.lem" =>
  "type x 'a = N of y 'a and y 'a = O of x 'a | Stop"]) := by decide +kernel
example : ¬checked (lem_files% ["coq_test.lem" =>
  "type x 'a = N of y 'a and y 'a = O of x bool"]) := by decide +kernel

end Silmaril.Logic.Lem.Datatype.Source.BackendTests
