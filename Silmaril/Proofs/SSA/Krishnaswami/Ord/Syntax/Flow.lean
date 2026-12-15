module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Interfaces.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Syntax.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

theorem proof_bound_disj : ∀ {m n : P.Node} {x : (A : S.Ty) × P.VarName A},
    x ∈ names (fun _ y => GVar.bnd m y) ∪ names (P.entName m) →
    x ∈ names (fun _ y => GVar.bnd n y) ∪ names (P.entName n) → m = n := by
  rintro m n ⟨A, v⟩ h₁ h₂
  change (∃ y : Var (P.bnd m) A, .bnd m y = v) ∨ ∃ e : Var (ent m) A, P.entName m e = v at h₁
  change (∃ y : Var (P.bnd n) A, .bnd n y = v) ∨ ∃ e : Var (ent n) A, P.entName n e = v at h₂
  rcases h₁ with ⟨y, hy⟩ | ⟨e, he⟩ <;> rcases h₂ with ⟨y', hy'⟩ | ⟨e', he'⟩
  · cases hy
    cases hy'
    rfl
  · cases hy
    rcases n with _ | ⟨B, ℓ⟩
    · cases e'
    · cases e' with
      | z => cases he'
      | s e' => cases e'
  · cases hy'
    rcases m with _ | ⟨B, ℓ⟩
    · cases e
    · cases e with
      | z => cases he
      | s e => cases e
  · rcases m with _ | ⟨B, ℓ⟩
    · cases e
    · rcases n with _ | ⟨B', ℓ'⟩
      · cases e'
      · cases e with
        | s e => cases e
        | z =>
          cases e' with
          | s e' => cases e'
          | z =>
            cases he
            cases he'
            rfl

theorem proof_inp_disj : ∀ {n : P.Node} {x : (A : S.Ty) × P.VarName A},
    x ∈ names (fun _ y => GVar.inp y) →
    x ∉ names (fun _ y => GVar.bnd n y) ∪ names (P.entName n) := by
  rintro n ⟨A, v⟩ h₁ h₂
  change ∃ x : Var Γ A, .inp x = v at h₁
  change (∃ y : Var (P.bnd n) A, .bnd n y = v) ∨ ∃ e : Var (ent n) A, P.entName n e = v at h₂
  obtain ⟨x, hx⟩ := h₁
  rcases h₂ with ⟨y, hy⟩ | ⟨e, he⟩
  · cases hx
    cases hy
  · cases hx
    rcases n with _ | ⟨B, ℓ⟩
    · cases e
    · cases e with
      | z => cases he
      | s e => cases e

end Iface

end SSA.Ord
