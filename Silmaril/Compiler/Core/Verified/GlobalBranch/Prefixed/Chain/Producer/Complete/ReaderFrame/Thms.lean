module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.RankedReaderFrame

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open CoreAdapter Continuation

theorem split_eq (body : Body) (f : Frame) (h : split body = some f) : body = f.body := splitProof body f h

/-- Reassemble the six local cuts using the actual branch and strong
sequences. The edge order follows the pinned cons-product order. -/
theorem exact_frame (s : Scope) (n : Nat) (p : Path) (f : Frame) (b : Bool) (g l r t : Nat)
    (h : Admitted s n p f b g l r t) (e : Eval) (tr : Order.Tree)
    (he : eval s (n+6) p f.body = some e) (ht : Order.resolve s (n+6) p f.body = some tr) :
    e.actions = [(g,true),(l,b),(r,!b),(t,true)] ∧
    tr.plan.ids = [g,l,r,t] ∧ tr.plan.po = [(r,t),(l,t),(g,t),(g,r),(g,l)] :=
  frameProof s n p f b g l r t h e tr he ht

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
