module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3

private def joined := decode (
  (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-body-vc3-v1.sexp"))

#guard (joined.map fun (c,j) => (check c j, j.value)) == some (true, 17)

-- Same equality slot, root, constructor and field value; only the typed
-- operand is substituted. This rejects a join mismatch, not VC validity.
#guard (joined.map fun (c,j) =>
  let wrong := {j with lhs := j.lhs + 1}
  (check c wrong, checkVC c wrong)) == some (false, true)
#guard (joined.map fun (c,j) => check c {j with bindingSlot := j.bindingSlot - 1}) == some false
#guard (joined.map fun (c,j) => check c {j with negatedSpecified := j.negatedSpecified + 1}) == some false
