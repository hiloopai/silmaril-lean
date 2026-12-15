module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Syntax

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

variable {S : Sig}

theorem Val.tm_ren {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (v : Val S Γ A) → (v.ren ρ).tm = v.tm.ren ρ :=
  Val.proof_tm_ren ρ

@[simp]
theorem Var.extSplit_extL {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (x : Var Γ A) →
    Var.extSplit Δ (Var.extL (Δ := Δ) x) = .inl x :=
  Var.proof_extSplit_extL

@[simp]
theorem Var.extSplit_extR {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (y : Var Δ A) →
    Var.extSplit Δ (Γ := Γ) (Var.extR y) = .inr y :=
  Var.proof_extSplit_extR

/-- Every variable of `Γ, Δ` is a variable of `Γ` or a variable of `Δ`. -/
theorem Var.ext_cases {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (x : Var (ext Γ Δ) A) →
    (∃ y : Var Γ A, x = Var.extL y) ∨ (∃ y : Var Δ A, x = Var.extR y) :=
  Var.proof_ext_cases

theorem mem_names {T : S.Ty → Type} {Γs : Ctx S} {ν : ∀ ⦃A : S.Ty⦄, Var Γs A → T A} {A : S.Ty}
    {t : T A} : (⟨A, t⟩ : (A : S.Ty) × T A) ∈ names ν ↔ ∃ x : Var Γs A, ν x = t :=
  Iff.rfl

end SSA.Ord
