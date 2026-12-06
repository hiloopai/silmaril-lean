module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

open Core CoreAdapter

/-- Both arms survive in order. One evaluated condition supplies the two
complementary masks and the conditional drop result. -/
theorem eval_branch (s : Scope) (n : Nat) (p : Path) (ann : List Annot)
    (c : TypedProfile.Pure) (l r : Body) (b : Bool) (x y : Eval)
    (hc : s.condition p c = some b) (hl : eval s n (child p 0) l = some x)
    (hr : eval s n (child p 1) r = some y) :
    eval s (n+1) p (.mk ann (.if_ c l r)) = some (Eval.branch b x y) := by
  simp [eval, hc, hl, hr]

/-- On the exact return wrapper, pure scoped expansions of the `run` and
`save` preserve all inner action guards. The wrapper drops continuation
because of the run, not because its substituted body drops anything. -/
theorem eval_wrapper (s : Scope) (p : Path) (body inner : Body) (c : BodyRead.Wrapper.Control)
    (checked : BodyRead.Wrapper.splitBody body = some (c,inner))
    (n : Nat) (e : Eval) (h : eval s (n+1) (p ++ [0,0,0,0]) inner = some e)
    {annR annS : List Annot} {runValue saveValue : TypedProfile.Pure}
    (run : s.expansion (p ++ [0,0,1]) = some (.mk annR (.pure runValue)))
    (save : s.expansion (p ++ [1]) = some (.mk annS (.pure saveValue))) :
    eval s (n+5) p body = some ⟨e.actions,true⟩ := by
  rw [(BodyRead.Wrapper.splitBody_iff body c inner).mp checked]
  exact wrapperProof s p c inner n e h run save

/-- The outer shape parsed by `selectSuffix` inserts the branch before the
return-wrapper left child. A non-dropping branch therefore cannot mask the
final load. The `run` drops the epilogue and the fallback `save`; neither
contributes an action. All paths here are in the enclosing reader. -/
theorem eval_readerFrame (s : Scope) (p : Path) (c : BodyRead.Wrapper.Control)
    (ann startAnn : List Annot) (pat startPat : Pattern Sym) (branch ret save inner : Body)
    (checked : BodyRead.Wrapper.splitBody (.mk ann (.sseq pat ret save)) = some (c,inner))
    (n : Nat) (bs : List (Preexec.ActionId × Bool)) (e : Eval)
    (hb : eval s (n+4) (p ++ [0,0]) branch = some ⟨bs,false⟩)
    (hi : eval s (n+1) (p ++ [0,1,0,0,0]) inner = some e)
    {annR annS : List Annot} {runValue saveValue : TypedProfile.Pure}
    (hr : s.expansion (p ++ [0,1,0,1]) = some (.mk annR (.pure runValue)))
    (hs : s.expansion (p ++ [1]) = some (.mk annS (.pure saveValue))) :
    eval s (n+6) p (.mk ann (.sseq pat (.mk startAnn (.sseq startPat branch ret)) save)) =
      some ⟨bs ++ e.actions,true⟩ :=
  readerFrameProof s p c ann startAnn pat startPat branch ret save inner checked n bs e hb hi hr hs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation
