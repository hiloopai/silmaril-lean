module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NullProof.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

private def wire := include_str "fixtures/global-reader-branch-vc-null-proof-v1.sexp"
private def install := decode (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp")
private def checks (input : String) : Option Bool := do
  return NullProof.check (← install) (← NullProof.decode input)

#guard checks wire == some true
-- The function-pointer recognizer is well-typed but has the wrong declaration.
#guard checks (wire.replace "(pnvi-recognizer 1" "(pnvi-recognizer 2") == some false
#guard checks (wire.replace "(alias 173 162" "(alias 173 161") == some false
#guard checks (wire.replace "(effective-tracker 1322" "(effective-tracker 1303") == some false

-- The swapped recognizer would actually make the clause false at fn.
example (n : NullProof.Node) (hc : n.constructorTag = 1) (ht : n.recognizerTag = 2) :
    ¬ NullProof.holds n (fun _ => (Body1.Pointer.fn : Body1.Pointer Unit)) := by
  simp [NullProof.holds, NullProof.nullary, hc, ht]
