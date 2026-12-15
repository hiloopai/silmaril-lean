module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

variable {S : Sig}

theorem Val.proof_tm_ren {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (v : Val S Γ A) → (v.ren ρ).tm = v.tm.ren ρ
  | .var _ => rfl
  | .unit => rfl
  | .pair v w => by simp [Val.ren, Val.tm, Tm.ren, Val.proof_tm_ren ρ v, Val.proof_tm_ren ρ w]
  | .inl v => by simp [Val.ren, Val.tm, Tm.ren, Val.proof_tm_ren ρ v]
  | .inr v => by simp [Val.ren, Val.tm, Tm.ren, Val.proof_tm_ren ρ v]

@[local simp]
theorem Var.proof_extSplit_extL {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (x : Var Γ A) →
    Var.extSplit Δ (Var.extL (Δ := Δ) x) = .inl x
  | [], _, _ => rfl
  | B :: Δ, Γ, x => by
      show Var.extStep (Var.extSplit Δ (Var.extL (Δ := Δ) (.s x))) = _
      rw [Var.proof_extSplit_extL Δ]
      rfl

@[local simp]
theorem Var.proof_extSplit_extR {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (y : Var Δ A) →
    Var.extSplit Δ (Γ := Γ) (Var.extR y) = .inr y
  | B :: Δ, Γ, .z => by
      show Var.extStep (Var.extSplit Δ (Var.extL (Δ := Δ) .z)) = _
      rw [Var.proof_extSplit_extL Δ]
      rfl
  | B :: Δ, Γ, .s y => by
      show Var.extStep (Var.extSplit Δ (Var.extR (Δ := Δ) y)) = _
      rw [Var.proof_extSplit_extR Δ]
      rfl

theorem Var.proof_ext_cases {A : S.Ty} : (Δ : Ctx S) → {Γ : Ctx S} → (x : Var (ext Γ Δ) A) →
    (∃ y : Var Γ A, x = Var.extL y) ∨ (∃ y : Var Δ A, x = Var.extR y)
  | [], _, x => .inl ⟨x, rfl⟩
  | B :: Δ, Γ, x => by
      rcases Var.proof_ext_cases Δ (Γ := B :: Γ) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · cases y with
        | z => exact .inr ⟨.z, rfl⟩
        | s y => exact .inl ⟨y, rfl⟩
      · exact .inr ⟨.s y, rfl⟩

end SSA.Ord
