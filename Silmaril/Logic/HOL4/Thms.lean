module

public import Silmaril.Logic.HOL4.Defs
import Silmaril.Proofs.Logic.HOL4.Semantics

@[expose] public section

/-! # Compositional agreement with the sorted HOL semantics -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O} {Γ : List (Ty O 0)} {A : Ty O 0}

@[simp] theorem Model.restrict_toKernel (M : Model S) : M.toKernel.restrict S = M :=
  Proofs.Logic.HOL4.restrict_toKernel M

theorem Term.closed_subst_ground (t : Term S [] A) (M : Model S) (τ : Fin 0 → Ty O 0) :
    HEq ((t.subst τ).closed M) (t.closed M) := by
  grind [Term.subst_ground, Fam.subst_ground]

theorem Term.eval_lower (t : Term S Γ A) (K : KernelModel O)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) :
    @HOL.Eval _ _ K.families.toHOL K.terms _ (context Γ) ν ρ t.lower.tm A.lower
      (t.denote (K.restrict S) ρ) :=
  Proofs.Logic.HOL4.eval_lower K t ν ρ

/-- Agreement with the checked HOL shallow value. -/
theorem Term.value_lower (t : Term S Γ A) (K : KernelModel O)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) :
    letI := K.families.toHOL
    letI := K.terms
    t.lower.typing.value ν ρ = t.denote (K.restrict S) ρ := by
  let _ := K.families.toHOL; let _ := K.terms
  exact (t.lower.eval_iff_value ν ρ _).1 (t.eval_lower K ν ρ)

/-- Both existence and uniqueness, for arbitrary environments and every
ground instance of a schematic term. -/
theorem Term.eval_lower_iff (t : Term S Γ A) (K : KernelModel O)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) (v : Value K.families A) :
    @HOL.Eval _ _ K.families.toHOL K.terms _ (context Γ) ν ρ t.lower.tm A.lower v ↔
      t.denote (K.restrict S) ρ = v := by
  letI := K.families.toHOL; letI := K.terms
  have h := t.eval_lower K ν ρ
  exact ⟨fun e => h.unique e, fun eq => eq ▸ h⟩

theorem Term.denote_eq_iff (t u : Term S Γ A) (M : Model S) (ρ : Env M.families Γ) :
    (t.eq u).denote M ρ = true ↔ t.denote M ρ = u.denote M ρ := by
  classical
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem Term.denote_all_iff (t : Term S (A :: Γ) .bool) (M : Model S) (ρ : Env M.families Γ) :
    (Term.all A t).denote M ρ = true ↔
      ∀ x, t.denote M (@HOL.extendBoundEnv _ M.families.toHOL _ _ A.lower x ρ) = true := by
  rw [Term.all, Term.denote_eq_iff]
  exact ⟨fun h x => congrFun h x, fun h => funext h⟩

end Silmaril.Logic.HOL4
