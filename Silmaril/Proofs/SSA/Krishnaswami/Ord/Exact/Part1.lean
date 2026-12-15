module

public import Silmaril.SSA.Krishnaswami.Ord.Exact.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Exact.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem Val.proof_ren_id {Γ : Ctx S} {A : S.Ty} : (v : Val S Γ A) → v.ren (Ren.id Γ) = v
  | .var _ => rfl
  | .unit => rfl
  | .pair v w => by simp only [Val.ren, Val.proof_ren_id v, Val.proof_ren_id w]
  | .inl v => by simp only [Val.ren, Val.proof_ren_id v]
  | .inr v => by simp only [Val.ren, Val.proof_ren_id v]

theorem Tmr.proof_ren_id {J : Ctx S} : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    τ.ren (Ren.id J) (Ren.id Γ) = τ
  | _, .br ℓ v => by simp only [Tmr.ren, Val.proof_ren_id]; rfl
  | _, .case v τ₁ τ₂ => by
      simp only [Tmr.ren, Val.proof_ren_id, Ren.lift_id, Tmr.proof_ren_id τ₁, Tmr.proof_ren_id τ₂]
  | _, .abort v => by simp only [Tmr.ren, Val.proof_ren_id]

theorem Blk.proof_ren_id {J : Ctx S} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    β.ren (Ren.id J) (Ren.id Γ) = β
  | _, _, .end_ τ => by simp only [Blk.ren, Tmr.proof_ren_id]
  | _, _, .let_ v β => by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, Blk.proof_ren_id β]
  | _, _, .pop p v β => by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, Blk.proof_ren_id β]
  | _, _, .eop f v β => by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, Blk.proof_ren_id β]
  | _, _, .letpair v β => by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, Blk.proof_ren_id β]

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {jmp' : P.Node → Ctx S} {κ : ∀ n, Ren (jmp' n) (P.jmp n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem proof_entName_shrinkJ (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    (P.shrinkJ jmp' κ).entName n e = P.entName n e := by
  rcases n with _ | ⟨B, ℓ⟩
  · cases e
  · cases e with
    | z => rfl
    | s e => cases e

theorem proof_scopeName_shrinkJ (n : P.Node) {Γs : Ctx S} {ν ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = ν x) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs) (P.bnd n)) A) :
    (P.shrinkJ jmp' κ).scopeName n ν' x = P.scopeName n ν x := by
  rcases Var.ext_cases (P.bnd n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
    · exact ((scopeName_extL_appL (P := P.shrinkJ jmp' κ) n ν' e).trans (proof_entName_shrinkJ n e)).trans
        (scopeName_extL_appL n ν e).symm
    · exact ((scopeName_extL_appR (P := P.shrinkJ jmp' κ) n ν' z).trans (h z)).trans
        (scopeName_extL_appR n ν z).symm
  · exact (scopeName_extR (P := P.shrinkJ jmp' κ) n ν' y).trans (scopeName_extR n ν y).symm

end Iface

section StrengthenLab

variable {J J' K : Ctx S}

theorem Tmr.proof_strengthenLab (κ : Ren J' J) : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    (∀ ⦃B : S.Ty⦄ (ℓ : Var J B), τ.Occ ℓ → ∃ y, κ y = ℓ) →
    ∃ τ' : Tmr S Γ J', τ'.ren κ (Ren.id Γ) = τ
  | _, .br ℓ v, h => by
      obtain ⟨y, rfl⟩ := h ℓ ⟨rfl, rfl⟩
      exact ⟨.br y v, by simp only [Tmr.ren, Val.proof_ren_id]⟩
  | _, .case v τ₁ τ₂, h => by
      obtain ⟨τ₁', h₁⟩ := Tmr.proof_strengthenLab κ τ₁ fun _ ℓ hℓ => h ℓ (.inl hℓ)
      obtain ⟨τ₂', h₂⟩ := Tmr.proof_strengthenLab κ τ₂ fun _ ℓ hℓ => h ℓ (.inr hℓ)
      exact ⟨.case v τ₁' τ₂', by simp only [Tmr.ren, Val.proof_ren_id, Ren.lift_id, h₁, h₂]⟩
  | _, .abort v, _ => ⟨.abort v, by simp only [Tmr.ren, Val.proof_ren_id]⟩

theorem Blk.proof_strengthenLab (κ : Ren J' J) : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    (∀ ⦃B : S.Ty⦄ (ℓ : Var J B), β.Occ ℓ → ∃ y, κ y = ℓ) →
    ∃ β' : Blk S Γ Δ J', β'.ren κ (Ren.id Γ) = β
  | _, _, .end_ τ, h => by
      obtain ⟨τ', hτ⟩ := Tmr.proof_strengthenLab κ τ h
      exact ⟨.end_ τ', by simp only [Blk.ren, hτ]⟩
  | _, _, .let_ v β, h => by
      obtain ⟨β', hβ⟩ := Blk.proof_strengthenLab κ β h
      exact ⟨.let_ v β', by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, hβ]⟩
  | _, _, .pop p v β, h => by
      obtain ⟨β', hβ⟩ := Blk.proof_strengthenLab κ β h
      exact ⟨.pop p v β', by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, hβ]⟩
  | _, _, .eop f v β, h => by
      obtain ⟨β', hβ⟩ := Blk.proof_strengthenLab κ β h
      exact ⟨.eop f v β', by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, hβ]⟩
  | _, _, .letpair v β, h => by
      obtain ⟨β', hβ⟩ := Blk.proof_strengthenLab κ β h
      exact ⟨.letpair v β', by simp only [Blk.ren, Val.proof_ren_id, Ren.lift_id, hβ]⟩

theorem Tmr.proof_Occ_of_ren (κ : Ren J K) {B : S.Ty} (ℓ : Var K B) : {Γ Γ' : Ctx S} →
    (ρ : Ren Γ Γ') → (τ : Tmr S Γ J) → (τ.ren κ ρ).Occ ℓ → ∃ y, τ.Occ y ∧ κ y = ℓ
  | _, _, _, .br y _, h => by
      obtain ⟨rfl, hy⟩ := h
      exact ⟨y, ⟨rfl, rfl⟩, hy⟩
  | _, _, ρ, .case _ τ₁ τ₂, h => by
      rcases h with h | h
      · obtain ⟨y, hy, e⟩ := Tmr.proof_Occ_of_ren κ ℓ ρ.lift τ₁ h
        exact ⟨y, .inl hy, e⟩
      · obtain ⟨y, hy, e⟩ := Tmr.proof_Occ_of_ren κ ℓ ρ.lift τ₂ h
        exact ⟨y, .inr hy, e⟩
  | _, _, _, .abort _, h => h.elim

end StrengthenLab

end SSA.Ord
