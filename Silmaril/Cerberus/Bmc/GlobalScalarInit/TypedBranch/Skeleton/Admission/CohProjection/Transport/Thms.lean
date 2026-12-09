module

public import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

open Cat (Env Matrix)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Transport source coherence from the installed roots to an independently
supplied local CAT environment, under active agreement of the exact dependency
cone. This imports no other CAT check or reverse model statement. -/
theorem local_coherence_of_check {n : Nat} (l : ExactRf.Linked sa m rf) (c : CatSource.Capture)
    (en : Enumerator.Capture) (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table)
    (r : HbProjection.Readouts) (q : Comparison) (built : prepare c i.graph t r = some q)
    (ok : check l c en it s i t r = true) (e : V ≃ Fin n) (localEnv : Env n)
    (agree : Cat.RC11.CoherenceSupport e q.env localEnv) : ∀ a, ¬ (Cat.RC11.coherence localEnv).Holds a a :=
  agree.coherence_iff.mp (coherence_of_check l c en it s i t r q built ok)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection
