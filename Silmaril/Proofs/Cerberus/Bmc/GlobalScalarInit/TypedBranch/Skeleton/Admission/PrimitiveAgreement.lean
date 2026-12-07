module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement

open Cat (Env vertices)

private theorem mem (a : V) : a ∈ vertices Branch.Rows := List.mem_ofFn.mpr ⟨a,rfl⟩

theorem agreementProof {n : Nat} (c : CatSource.Capture) (t : Table) (e : V ≃ Fin n) (η : Env n)
    (ok : compare c t e η = true) :
    (∀ a, guard t a = some (η.active (e a))) ∧
    (∀ a b, η.active (e a) = true → η.active (e b) = true →
      observed c t "rf-map" a b = some (η.baseRel .rf (e a) (e b)) ∧
      observed c t "co-map" a b = some (η.baseRel .co (e a) (e b))) := by
  simp only [compare, Bool.and_eq_true] at ok
  refine ⟨fun a => beq_iff_eq.mp (List.all_eq_true.mp ok.1 a (mem a)), ?_⟩
  intro a b ha hb
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok.2 a (mem a)) b (mem b)
  simpa [ha, hb, Bool.and_eq_true] using h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement
