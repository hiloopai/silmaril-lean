module

public import Silmaril.Semantics.SparcTso.Fence.Defs
public import Silmaril.Semantics.SparcTso.Laws.Defs
import Silmaril.Proofs.Semantics.SparcTso.Fence.Basic

/-!
# SPARC TSO fences: laws

Kavanagh–Brookes (arXiv:1711.00931v4) §3.5. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Fence.Basic`.

* Embedding a fence-free command does not change its `P_B` or `P_T`.
* `P_T_L(fence)` agrees, up to isomorphism, with the paper's clause
  `{(L;{δ}, [])}` (`fencePt`).
* A fence empties the buffer: after `c; fence` nothing is buffered, while
  `x := v; skip` can end with `x := v` still buffered.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem FCmd.ofCmd_pb (c : Cmd Loc Val) : (FCmd.ofCmd c).pb = c.pb :=
  Proofs.Semantics.SparcTso.Fence.ofCmd_pb c

theorem FCmd.ofCmd_pt (c : Cmd Loc Val) : (FCmd.ofCmd c).pt = c.pt :=
  Proofs.Semantics.SparcTso.Fence.ofCmd_pt c

/-- `P_T_L(fence) = {(L;{δ}, [])}` up to isomorphism. -/
theorem FCmd.pt_fence (L : Buf Loc Val) :
    SetEquiv ((FCmd.fence : FCmd Loc Val).pt L) (fencePt L) :=
  Proofs.Semantics.SparcTso.Fence.pt_fence L

theorem FCmd.pt_fence_buf {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ (FCmd.fence : FCmd Loc Val).pt L) : q.2 = [] :=
  Proofs.Semantics.SparcTso.Fence.pt_fence_buf h

/-- After `c; fence` the buffer is empty. -/
theorem FCmd.pt_seq_fence_buf (c : FCmd Loc Val) {L : Buf Loc Val}
    {q : TPomset Loc Val × Buf Loc Val} (h : q ∈ (FCmd.seq c .fence).pt L) : q.2 = [] :=
  Proofs.Semantics.SparcTso.Fence.pt_seq_fence_buf c h

/-- `x := v; skip` may end with `x := v` still buffered. -/
theorem FCmd.assign_skip_buffered (x : Loc) (v : Val) :
    ∃ P, (P, [(x, v)]) ∈ (FCmd.seq (.assign x (.val v)) .skip : FCmd Loc Val).pt [] :=
  Proofs.Semantics.SparcTso.Fence.assign_skip_buffered x v

end Silmaril.Semantics.SparcTso
