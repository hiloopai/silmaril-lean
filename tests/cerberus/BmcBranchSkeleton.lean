module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.SkeletonV1.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.SkeletonV1.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
open SkeletonV1 Silmaril.Logic.Smt

private def fixture := include_str "fixtures/global-reader-branch-skeleton-v1.sexp"

/-- Compare the actual accumulated arm guards structurally: the shared scope
and continuation tests are retained; only the named decision is negated. -/
private def oppositeArms : SE → SE → Bool
  | .list [.atom "and", x, .list [.atom "and", y, .list [.atom "and", d, z]]],
    .list [.atom "and", x', .list [.atom "and", y', .list [.atom "and", .list [.atom "not", d'], z']]] =>
      match d with
      | .list [.atom "const", .atom _, .atom "bool"] => decide (x = x' ∧ y = y' ∧ z = z' ∧ d = d')
      | _ => false
  | _, _ => false

private def indexed (xs : List (Fin Rows × Fin Rows)) : Edges :=
  xs.map fun (a,b) => (a.val,b.val)

#guard (do
  let c ← decode fixture
  let [_,_,guardRead,yes,no,result] := c.rows | .error "six upstream rows"
  return c.functionKey == 484 && c.initialThread == -1 && c.initial == [0] && c.ordinary == [1,2,3,4,5] &&
    c.rows.map (fun a => (a.id, a.kind, a.positive)) == [
      (0,.store,true), (1,.store,true), (2,.load,true), (3,.store,false), (4,.store,false), (5,.load,true)] &&
    oppositeArms yes.guard no.guard && decide (guardRead.guard ≠ result.guard) &&
    c.rawPo == [(1,5),(1,4),(1,3),(1,2),(0,5),(0,4),(0,3),(0,2),(0,1),(4,5),(3,5),(2,5),(2,4),(2,3)] &&
    c.po == indexed poRows && c.rawCtrl == indexed ctrlRows && c.ctrl == indexed ctrlRows
  : Except String Bool).toOption == some true

#guard (decode (fixture.replace "(ordinary (1 2 3 4 5))" "(ordinary (1 2 3 5))")).toOption.isNone
#guard (decode (fixture.replace "(raw-ctrl ((2 4) (2 3)))" "(raw-ctrl ((2 4) (2 99)))")).toOption.isNone
#guard (decode (fixture.replace "(ctrl ((2 4) (2 3)))" "(ctrl ((2 3)))")).toOption.isNone
#guard (decode (fixture.replace "(not false)" "(unsupported false)")).toOption.isNone
#guard (decode (fixture.replace "(4 0 store-int-na neg " "(3 0 store-int-na neg ")).toOption.isNone
