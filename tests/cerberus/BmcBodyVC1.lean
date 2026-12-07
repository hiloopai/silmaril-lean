module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1

private def joined := decode (
  (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-body-vc1-v1.sexp"))

#guard (joined.map fun (c,j) => (check c j, j.bound, j.field)) == some (true, 0, 1)

-- Keep the address, tag, and pointer reference fixed; change only provenance.
#guard (joined.map fun (_,j) =>
  (positive j (fun _ => .allocated j.field ()) (fun _ => 99),
   positive j (fun _ => .allocated j.bound ()) (fun _ => 99))) == some (true, false)

-- Provenance and address of the RHS are unchanged, but not joined to the VC.
#guard (joined.map fun (c,j) => check c {j with lhs := j.lhs + 1}) == some false
#guard (joined.map fun (c,j) => check c {j with selector := j.selector + 1}) == some false
#guard (joined.map fun (c,j) => check c {j with field := j.bound}) == some false
