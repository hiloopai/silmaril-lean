module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement

open Cat (Env)

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Extensional activity and oriented primitive agreement on one admitted cut.
Every active cell agrees with a typed Boolean observation, not a default. -/
theorem agreement_of_check {n : Nat} (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (e : V ≃ Fin n) (η : Env n)
    (ok : check l c en it s i t e η = true) :
    (∀ a, guard t a = some (η.active (e a))) ∧
    (∀ a b, η.active (e a) = true → η.active (e b) = true →
      observed c t "rf-map" a b = some (η.baseRel .rf (e a) (e b)) ∧
      observed c t "co-map" a b = some (η.baseRel .co (e a) (e b))) :=
  agreementProof c t e η (by simp only [check, Bool.and_eq_true] at ok; exact ok.2)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement
