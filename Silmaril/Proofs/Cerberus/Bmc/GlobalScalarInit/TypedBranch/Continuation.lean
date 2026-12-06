module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

open Core CoreAdapter

/-- The operands of the inlined pure continuations may differ after
substitution. Neither operand is read by the action/drop passes. -/
theorem wrapperProof (s : Scope) (p : Path) (c : BodyRead.Wrapper.Control) (inner : Body)
    (n : Nat) (e : Eval) (h : eval s (n+1) (p ++ [0,0,0,0]) inner = some e)
    {annR annS : List Annot} {runValue saveValue : TypedProfile.Pure}
    (run : s.expansion (p ++ [0,0,1]) = some (.mk annR (.pure runValue)))
    (save : s.expansion (p ++ [1]) = some (.mk annS (.pure saveValue))) :
    eval s (n+5) p (c.typedBody inner) = some ⟨e.actions,true⟩ := by
  simp [BodyRead.Wrapper.Control.typedBody, BodyRead.Wrapper.Control.body,
    BodyRead.Wrapper.Control.transfer, BodyRead.Wrapper.Control.epilogue, BodyRead.Wrapper.Control.save,
    eval, child, List.append_assoc, h, run, save, Eval.seq, Eval.guard]

theorem readerFrameProof (s : Scope) (p : Path) (c : BodyRead.Wrapper.Control)
    (ann startAnn : List Annot) (pat startPat : Pattern Sym) (branch ret save inner : Body)
    (checked : BodyRead.Wrapper.splitBody (.mk ann (.sseq pat ret save)) = some (c,inner))
    (n : Nat) (bs : List (Preexec.ActionId × Bool)) (e : Eval)
    (hb : eval s (n+4) (p ++ [0,0]) branch = some ⟨bs,false⟩)
    (hi : eval s (n+1) (p ++ [0,1,0,0,0]) inner = some e)
    {annR annS : List Annot} {runValue saveValue : TypedProfile.Pure}
    (hr : s.expansion (p ++ [0,1,0,1]) = some (.mk annR (.pure runValue)))
    (hs : s.expansion (p ++ [1]) = some (.mk annS (.pure saveValue))) :
    eval s (n+6) p (.mk ann (.sseq pat (.mk startAnn (.sseq startPat branch ret)) save)) =
      some ⟨bs ++ e.actions,true⟩ := by
  have eq := (BodyRead.Wrapper.splitBody_iff _ _ _).mp checked
  unfold BodyRead.Wrapper.Control.typedBody BodyRead.Wrapper.Control.body at eq
  injection eq with _ en
  injection en with _ er es
  rw [er, es]
  simp [BodyRead.Wrapper.Control.transfer, BodyRead.Wrapper.Control.epilogue, BodyRead.Wrapper.Control.save,
    eval, child, List.append_assoc, hb, hi, hr, hs, Eval.seq, Eval.guard]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation
