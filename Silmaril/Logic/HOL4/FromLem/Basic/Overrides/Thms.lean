module

public import Silmaril.Logic.HOL4.FromLem.Basic.Overrides.Defs
import Silmaril.Logic.HOL4.FromLem.Basic.Examples

public section

/-! # Sound omission of the Eq dictionary for the selected HOL4 overrides -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Overrides

open Lem
variable (B : (D : Core.TypeModel) → Elaboration.Basis D) (q : @Sugar.Full table _ (B table).reference)
  (A : HOL.Pointed) (dict : Dict A)

theorem agrees_true (x y : A.carrier) : via B q false A dict x y = true ↔ x = y := by
  rw [agrees_eq]
  exact (Source.Checked.realized B q).shallow (Source.Checked.eqRef B q) (Source.Checked.eqRef_key B q) (fun _ => A) x y

theorem disagrees_true (x y : A.carrier) : via B q true A dict x y = true ↔ x ≠ y := by
  rw [disagrees_eq, Bool.not_eq_true', Bool.eq_false_iff]
  exact (agrees_true B q A dict x y).not

/-- Omission is justified for these two selected methods at every source type. -/
theorem dictionary_irrel (negated : Bool) (other : Dict A) :
    via B q negated A dict = via B q negated A other := by
  cases negated
  · rw [agrees_eq, agrees_eq]
  · funext x y; rw [disagrees_eq, disagrees_eq, agrees_eq, agrees_eq]

variable {O : TypeOps} {S : HOL4.Signature O}

/-- An inlined equality needs no declared constant or equation. -/
theorem inline_kernel (K : KernelModel O) (T : Ty O 0) (d : Dict (pointed K.families T))
    (ν : @HOL.FreeEnv _ K.families.toHOL) {Γ : List (Ty O 0)} (η : Env K.families Γ) :
    letI := K.families.toHOL
    letI := K.terms
    HEq ((eqT (S := S) T).lower.typing.value ν η) (via B q false _ d) := by
  rw [agrees_eq]
  exact exported_kernel (Source.Checked.eqRef B q) (Source.Checked.eqRef_key B q)
    (Source.Checked.realized B q) K T ν η

/-- Every source dictionary gives the same function at the kernel carrier. -/
theorem body (M : Model S) (negated : Bool) (fresh : S.lookup (key negated) = none) (σ : Fin 1 → Ty O 0)
    (d : Dict (pointed M.families (σ 0))) :
    HEq ((declaration negated fresh).meaning M σ) (via B q negated _ d) := by
  cases negated
  · exact (eqT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) (pointed_carrier _ _).symm _).mpr
      (agrees_true B q _ d)
  · exact (neT_heq_iff (Δ := []) M _ (@HOL.emptyBoundEnv _ M.families.toHOL) (pointed_carrier _ _).symm _).mpr
      (disagrees_true B q _ d)

theorem kernel_iff (K : KernelModel O) (negated : Bool) (fresh : S.lookup (key negated) = none)
    (σ : Fin 1 → Ty O 0) (dict : Dict (pointed K.families (σ 0))) (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    let d := declaration negated fresh
    (∃ f, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) σ).lower.tm
      (d.scheme.type.subst σ).lower f ∧ HEq f (via B q negated _ dict)) ↔
        (kernelRoom O).Sat (.mk K) (d.equation σ).lower :=
  let d := declaration negated fresh
  d.eval_heq_iff (Γ := []) K σ (body B q ((K.restrict d.target).reduct d.inclusion) negated fresh σ dict)
    ν (@HOL.emptyBoundEnv _ K.families.toHOL)

theorem models (H : Families O) : ∃ M : Model (negative O).target, M.families = H ∧
    (∀ σ, ((negative O).equation σ).closed M = true) ∧
    (∀ σ, ((positive O).equation σ).closed (M.reduct (negative O).inclusion) = true) := by
  let N := (positive O).expand (Model.empty H)
  exact ⟨(negative O).expand N, rfl, (negative O).expand_models N,
    by rw [Definition.reduct_expand]; exact (positive O).expand_models _⟩

/-- Even a dictionary returning true for every comparison cannot change the selected override. -/
example : via Source.basis (Source.full table) false ⟨Bool, false⟩
    (fun _ _ => true, fun _ _ => true, false) false true = false :=
  Bool.eq_false_iff.mpr (mt (agrees_true _ _ _ _ _ _).mp Bool.false_ne_true)

end Silmaril.Logic.HOL4.FromLem.Basic.Overrides
