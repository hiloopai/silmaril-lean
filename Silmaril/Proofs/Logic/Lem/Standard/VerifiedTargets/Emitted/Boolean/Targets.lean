module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Targets

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Proofs

open Library.Boolean HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {Γ : List (HOL4.Ty O 0)} (N : HOL4.Model S)

private theorem neg (x : HOL4.Term S Γ .bool) (η : HOL4.Env N.families Γ) :
    (x.eq (.bool false)).denote N η = !(x.denote N η) := by
  apply Bool.eq_iff_iff.mpr
  erw [HOL4.Term.denote_eq_iff]
  change (x.denote N η : Bool) = false ↔ _
  cases x.denote N η <;> simp; rfl

theorem binary_eq (b : Binary) (x y : HOL4.Term S Γ .bool) (η : HOL4.Env N.families Γ) :
    (binary b x y).denote N η = (Op.bin b).result (x.denote N η) (y.denote N η) := by
  have eq : (x.eq y).denote N η = (@BEq.beq Bool _ (x.denote N η) (y.denote N η)) := by
    apply Bool.eq_iff_iff.mpr
    erw [HOL4.Term.denote_eq_iff]; exact (beq_iff_eq (α := Bool)).symm
  cases b <;> unfold binary Op.result
  · apply Bool.eq_iff_iff.mpr
    exact (HOL4.Term.denote_conj_iff ..).trans Bool.and_eq_true_iff.symm
  · apply Bool.eq_iff_iff.mpr
    erw [HOL4.Term.denote_implies_iff, neg]
    cases x.denote N η <;> cases y.denote N η <;> simp; rfl
  · apply Bool.eq_iff_iff.mpr
    erw [HOL4.Term.denote_implies_iff]
    cases x.denote N η <;> cases y.denote N η <;> simp; rfl
  · exact eq
  · exact (neg N _ η).trans (congrArg Bool.not eq)

theorem operation {D : Core.TypeModel} (B : HOL4.FromLem.Library O) (x : Core.Ref fragment 0) :
    Globals.AgreesAt (globals B) (@model D) N Fin.elim0 x := by
  obtain ⟨_, ⟨o⟩, σ⟩ := x
  intro Δ η
  cases o with
  | neg =>
    apply heq_of_eq
    funext x
    exact neg N (.var .here) (@HOL.extendBoundEnv _ N.families.toHOL _ _ .boolTy x η)
  | bin b =>
    apply heq_of_eq
    funext x y
    let env := @HOL.extendBoundEnv _ N.families.toHOL _ _ .boolTy y
      (@HOL.extendBoundEnv _ N.families.toHOL _ _ .boolTy x η)
    have h := binary_eq N b (Γ := .bool :: .bool :: Δ.map (HOL4.Fam.subst Fin.elim0)) (.var (.there .here)) (.var .here) env
    cases b <;> exact h

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Proofs
