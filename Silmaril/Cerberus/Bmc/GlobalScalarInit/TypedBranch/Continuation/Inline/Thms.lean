module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ContinuationInline

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline

open Core CoreAdapter BodyRead.Wrapper

/-- On the parsed reader frame the label search reaches the right-hand
save, binds its singleton formal to the actual run argument and default,
and installs the two distinct entries. `miss` is a source lookup result,
not an assumption about the inline map. -/
theorem reader_registered (uid : Path → Option Nat) (root : Path) (n : Nat)
    (c : Control) (ann startAnn : List Annot) (pat startPat : Pattern Sym)
    (branch ret save inner : Body) (i j : Nat)
    (checked : splitBody (.mk ann (.sseq pat ret save)) = some (c,inner))
    (miss : findLabel c.runLabel (n+3) branch = some none)
    (label : c.saveLabel.key = c.runLabel.key) (formal : c.saved.key = c.returned.key)
    (ri : uid (root ++ [0,1,0,1]) = some i) (sj : uid (root ++ [1]) = some j) (distinct : i ≠ j) :
    reader uid true (n+5) root (.mk ann (.sseq pat (.mk startAnn (.sseq startPat branch ret)) save)) =
      some (registered c i j) :=
  readerProof uid root n c ann startAnn pat startPat branch ret save inner i j checked miss label formal ri sj distinct

/-- After registration both passes see the actual substituted pure bodies
at their source paths, even when the incoming inline map was empty. -/
theorem registered_expansions (s : Scope) (root : Path) (c : Control) (i j : Nat)
    (ri : s.uid (root ++ [0,1,0,1]) = some i) (sj : s.uid (root ++ [1]) = some j) (distinct : i ≠ j) :
    ((registered c i j).install s).expansion (root ++ [0,1,0,1]) = some (registered c i j).run ∧
    ((registered c i j).install s).expansion (root ++ [1]) = some (registered c i j).save := by
  simp [Entries.install, Scope.expansion, Entries.lookup, registered, ri, sj, Ne.symm distinct]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Inline
