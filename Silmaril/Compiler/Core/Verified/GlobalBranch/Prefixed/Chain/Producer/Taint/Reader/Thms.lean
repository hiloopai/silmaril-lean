module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Alignment.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.RankedReaderTaint

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame

open CoreAdapter Continuation ActionCache

/-- Both arm roots occur as actual children of the branch in the visit
log, independently of the condition or of any taint result. -/
theorem arm_visits (s : Scope) (n : Nat) (p : Path) (f : Frame) (xs : List Visit)
    (h : visits s (n+6) p f.body = some xs) :
    (⟨n+1,p ++ [0,0,1,1,0],f.yes⟩ : Visit) ∈ xs ∧
    (⟨n+1,p ++ [0,0,1,1,1],f.no⟩ : Visit) ∈ xs := armVisitsProof s n p f xs h

/-- Reassemble the scoped taint transitions. The only control candidates
are produced at the branch by the pinned fold/cons Cartesian product. -/
theorem taint_frame (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path) (e : Taint.Env)
    (f : Frame) (g l r : Nat) (c : TaintCuts s expand n p e f g)
    (lid : s.ids (p ++ [0,0,1,1,0]) = some [l]) (rid : s.ids (p ++ [0,0,1,1,1]) = some [r])
    (out : Taint.Output) (h : Taint.walkWith s expand (n+6) p e f.body = some out) :
    out.deps.ctrl = [(g,r),(g,l)] := taintFrameProof s expand n p e f g l r c lid rid out h

/-- The branch adds only control edges; address/data lists are built by
concatenating the actual local contributions, in traversal order. -/
theorem memory_frame (s : Taint.Scope) (expand : Expansions) (n : Nat) (p : Path) (e : Taint.Env)
    (f : Frame) (g : Nat) (c : TaintCuts s expand n p e f g) (clean : c.MemoryClean)
    (out : Taint.Output) (h : Taint.walkWith s expand (n+6) p e f.body = some out) :
    out.deps.addr = [] ∧ out.deps.data = [] := memoryFrameProof s expand n p e f g c clean out h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.ReaderFrame
