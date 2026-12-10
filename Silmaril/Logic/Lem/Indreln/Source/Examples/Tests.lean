module

import Silmaril.Logic.Lem.Indreln.Source.Examples.Defs
meta import Silmaril.Logic.Lem.Indreln.Source.Examples.Defs

/-! The reduce declaration from tests/backends/textests/out10.lem,
with whitespace and comments elided. See NOTICES/Lem/LICENSE. -/

namespace Silmaril.Logic.Lem.Indreln.Source.Examples

private def reduce := "type var = string
type term = T_var of var | T_lam of var * term | T_app of term * term
indreln
[reduce : term -> term -> bool witness type reduce_witness; check reduce_check; eval : input -> output]
ax_app: forall x t1 v2 .
(is_val_of_term v2) ==> reduce (T_app (T_lam x t1) v2) (tsubst_term v2 x t1)
and
ctx_app_fun: forall t1 t t1' .
(reduce t1 t1') ==> reduce (T_app t1 t) (T_app t1' t)
and
ctx_app_arg: forall v t1 t1' .
(is_val_of_term v) && (reduce t1 t1') ==> reduce (T_app v t1) (T_app v t1')"

#guard (Surface.parseFileNamed "out10.lem" reduce).toOption.any fun f =>
  (testFile f).toOption == some true

end Silmaril.Logic.Lem.Indreln.Source.Examples
