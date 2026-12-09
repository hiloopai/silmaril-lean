module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline

open Core CoreAdapter BodyRead.Wrapper

theorem readerProof (uid : Path → Option Nat) (root : Path) (n : Nat)
    (c : Control) (ann startAnn : List Annot) (pat startPat : Pattern Sym)
    (branch ret save inner : Body) (i j : Nat)
    (checked : splitBody (.mk ann (.sseq pat ret save)) = some (c,inner))
    (miss : findLabel c.runLabel (n+3) branch = some none)
    (label : c.saveLabel.key = c.runLabel.key) (formal : c.saved.key = c.returned.key)
    (ri : uid (root ++ [0,1,0,1]) = some i) (sj : uid (root ++ [1]) = some j) (distinct : i ≠ j) :
    reader uid true (n+5) root (.mk ann (.sseq pat (.mk startAnn (.sseq startPat branch ret)) save)) =
      some (registered c i j) := by
  have eq := (splitBody_iff _ _ _).mp checked
  unfold Control.typedBody Control.body at eq
  injection eq with _ en
  injection en with _ er es
  rw [er, es]
  simp [reader, build, seqAt, findLabel, Control.transfer, Control.save, Control.epilogue, Control.savedBody,
    miss, label, formal, bindArguments, substitute, ri, sj, distinct, registered, replaced, Control.conversion]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline
