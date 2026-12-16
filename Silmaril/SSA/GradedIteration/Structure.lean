module

public import Silmaril.SSA.GradedIteration.Defs
import Silmaril.Proofs.SSA.GradedIteration.Structure

/-! # Substitution and translation of structural bounds -/

public section

namespace SSA.GradedIteration.Grades

universe g
variable {S : Sig} {G : Type g} [SemilatticeSup G] [OrderBot G] (d : Grades S G)
  {ε : Eff} {Γ Ξ : Ctx S} {A : S.Ty} {L M : S.LTy} {P : S.CTy}

@[simp] theorem direct_up (v : Tm S .pure Γ A) : d.direct (v.up (ε := ε)) = ⊥ :=
  Silmaril.Proofs.SSA.GradedIteration.direct_up d v

@[simp] theorem direct_ren (a : Tm S ε Γ A) (ρ : Ren Γ Ξ) :
    d.direct (a.ren ρ) = d.direct a :=
  Silmaril.Proofs.SSA.GradedIteration.direct_ren d a ρ

@[simp] theorem direct_subst (a : Tm S ε Γ A) (σ : Subst Γ Ξ) :
    d.direct (a.subst σ) = d.direct a :=
  Silmaril.Proofs.SSA.GradedIteration.direct_subst d a σ

@[simp] theorem control_ren (t : LTm S Γ L P) (ρ : Ren Γ Ξ) :
    d.control (t.ren ρ) = d.control t :=
  Silmaril.Proofs.SSA.GradedIteration.control_ren d t ρ

@[simp] theorem control_subst (t : LTm S Γ L P) (σ : Subst Γ Ξ) :
    d.control (t.subst σ) = d.control t :=
  Silmaril.Proofs.SSA.GradedIteration.control_subst d t σ

theorem control_pure {t : LTm S Γ L P} (h : LTm.Pure t) : d.control t = ⊥ :=
  Silmaril.Proofs.SSA.GradedIteration.control_pure d h

theorem direct_D (t : LTm S Γ L P) : d.direct t.D = d.control t :=
  Silmaril.Proofs.SSA.GradedIteration.direct_D d t

theorem control_dispatch (v : Tm S .pure Γ M.erase) (t : Lbl S Γ L M) :
    d.control (LTm.dispatch M v t) ≤ d.control t :=
  Silmaril.Proofs.SSA.GradedIteration.control_dispatch d v t

theorem control_Cren {q : G} (a : Tm S ε Γ A) (ρ : Ren Γ Ξ) (r : Reg S (A :: Ξ) L)
    (ha : d.direct a ≤ q) (hr : d.control r ≤ q) : d.control (a.Cren ρ r) ≤ q :=
  Silmaril.Proofs.SSA.GradedIteration.control_Cren d a ρ r ha hr

theorem control_ssubst {q : G} (u : LTm S Γ M P) (t : Lbl S Γ L M)
    (hu : d.control u ≤ q) (ht : d.control t ≤ q) : d.control (u.ssubst t) ≤ q :=
  Silmaril.Proofs.SSA.GradedIteration.control_ssubst d u t hu ht

theorem pure_of_control (hop : ∀ f, d.cost f ≠ ⊥) (hloop : d.loop ⊥ ≠ ⊥)
    (t : LTm S Γ L P) (h : d.control t = ⊥) : LTm.Pure t :=
  Silmaril.Proofs.SSA.GradedIteration.pure_of_control d hop hloop t h

theorem pure_of_direct (hop : ∀ f, d.cost f ≠ ⊥) (hloop : d.loop ⊥ ≠ ⊥)
    (a : Tm S ε Γ A) (h : d.direct a = ⊥) : ∃ v : Tm S .pure Γ A, v.up = a :=
  Silmaril.Proofs.SSA.GradedIteration.pure_of_direct d hop hloop a h

/-- The structural bound can overestimate the continuation cost,
for example when an abort discards the continuation. -/
theorem control_C (a : Tm S ε Γ A) (r : Reg S (A :: Γ) L) :
    d.control (a.C r) ≤ d.direct a ⊔ d.control r :=
  d.control_Cren a _ r le_sup_left le_sup_right

theorem control_C_dispatch (a : Tm S ε Γ L.erase) :
    d.control (a.C (LTm.dispatch L (.var .z) .stoup)) ≤ d.direct a :=
  d.control_Cren a _ _ le_rfl ((d.control_dispatch _ _).trans bot_le)

theorem boolean_direct (a : Tm S ε Γ A) :
    (boolean S).direct a = false ↔ ∃ v : Tm S .pure Γ A, v.up = a :=
  ⟨(boolean S).pure_of_direct (fun _ => Bool.noConfusion) Bool.noConfusion a,
    fun ⟨v, h⟩ => h ▸ (boolean S).direct_up v⟩

theorem boolean_control (t : LTm S Γ L P) : (boolean S).control t = false ↔ LTm.Pure t :=
  ⟨(boolean S).pure_of_control (fun _ => Bool.noConfusion) Bool.noConfusion t,
    (boolean S).control_pure⟩

/-- At a closed bound this is the common-effect typing rule of the notes. -/
theorem iter_iff {q : G} (hq : d.loop q = q) {B : S.Ty} (a : Tm S .imp Γ A)
    (b : Tm S .imp (A :: Γ) (.sum B A)) :
    d.direct (.iter a b) ≤ q ↔ d.direct a ≤ q ∧ d.direct b ≤ q := by
  rw [direct, sup_le_iff, (d.loop.isClosed_iff.mpr hq).closure_le_iff]

theorem fix_iff {q : G} (hq : d.loop q = q) {N : S.LTy} (s : Lbl S Γ L M)
    (t : Lbl S Γ (.prod M N) N) :
    d.control (.fix s t) ≤ q ↔ d.control t ≤ q ∧ d.control s ≤ q := by
  rw [Grades.control, sup_le_iff, (d.loop.isClosed_iff.mpr hq).closure_le_iff]

end SSA.GradedIteration.Grades
