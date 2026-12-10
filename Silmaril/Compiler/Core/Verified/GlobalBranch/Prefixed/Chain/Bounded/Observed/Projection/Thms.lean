module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.ObservedProjection

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection

variable (s : Layout) (x : Cut)

/-- Last update wins, including for endpoints discarded by the thread
filter. The recorded snapshot agrees on this entire domain. -/
theorem roles (h : Assembly s x) (i : Nat) (hi : i ∈ s.ids) :
    x.final i = some ⟨i,s.thread i⟩ ∧ (x.snapshot.lookup i).map Row.role = x.final i :=
  Proofs.roles s x h i hi

/-- The ID/thread projection is forced by the pre-stage assembly alone.
The explicit initializer's fan and the complete internal reader order
survive with multiplicities. Create contributes no same-thread edge. -/
theorem ordered (h : Assembly s x) : x.run = some s.prediction :=
  Proofs.ordered s x h

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)
  (a : EndOf q n) (b : Bool) (es : List Skeleton.Emission) (ws : List WriteRow)

/-- Transport the retained reader rows, internal PO and control endpoints
to the checked bounded replay. Both arms are registered at either bit.
No post-stage output, evaluation of native terms or RF is assumed. -/
theorem aligned (leaves : List Row) (c : Certificate q a b x es ws leaves) :
    ∃ o, x.run = some o ∧ Aligned q a b c.names o :=
  Proofs.aligned x q a b es ws leaves c

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection
