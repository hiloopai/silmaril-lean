module

public import Silmaril.SSA.GradedIteration.Exact
public import Silmaril.SSA.GradedIteration.Feedback

/-! # When feedback needs its structural grade -/

@[expose] public section

namespace SSA.GradedIteration.Outcomes

open TypeModel

variable {S : Sig} {Γ : Ctx S} {L : S.LTy}

/-- Selecting the left component exits immediately. -/
def immediate : Lbl S Γ L L := .fix .stoup (.fst .stoup)

theorem immediate_eqv : LEqv (immediate (Γ := Γ) (L := L)) .stoup :=
  (LEqv.fix_beta .stoup (.fst .stoup)).trans (.fst_pair _ _)

theorem immediateAt {G : Type*} [SemilatticeSup G] [OrderBot G] (d : Grades S G) :
    d.controlAt ⊥ (immediate (Γ := Γ) (L := L)) :=
  ⟨.stoup, immediate_eqv.symm, le_rfl⟩

/-- Even the Boolean structural grade fails to descend to the native quotient. -/
theorem control_not_invariant :
    LEqv (immediate (Γ := Γ) (L := L)) .stoup ∧
    (boolean S).control (immediate (Γ := Γ) (L := L)) ≠
      (boolean S).control (.stoup : Lbl S Γ L L) :=
  ⟨immediate_eqv, Bool.noConfusion⟩

/-- The same failure occurs in the direct theory, by translation. -/
theorem direct_not_invariant :
    Eqv (immediate (Γ := Γ) (L := L)).D (LTm.stoup : Lbl S Γ L L).D ∧
    (boolean S).direct (immediate (Γ := Γ) (L := L)).D ≠
      (boolean S).direct (LTm.stoup : Lbl S Γ L L).D := by
  rw [Grades.direct_D, Grades.direct_D]
  exact ⟨Eqv.of_LEqv immediate_eqv, control_not_invariant.2⟩

/-- Assign every effectful primitive the partial-function bound. -/
def partialGrades (S : Sig) : Grades S Flags := ⟨fun _ => (true, false), loop⟩

theorem trivInterp_cost [IsEmpty S.POp] (f : S.EOp) :
    filtration.allowed ((partialGrades S).cost f) ((trivInterp S).eop f) :=
  fun _ => ⟨Bool.noConfusion, fun _ => Set.subsingleton_empty⟩

/-- Even modulo all label equations, the back edge cannot lose its permission
for an empty exit set. The witness model requires no pure instructions. -/
theorem backEdgeAt_iff (S : Sig) [IsEmpty S.POp] (q : Flags) :
    (partialGrades S).controlAt q (backEdge (Γ := []) (L := .arr .unit)) ↔ q.1 = true :=
  ⟨fun h => Bool.eq_true_of_not_eq_false fun e => backEdge_not_total (trivInterp S) e
      ((partialGrades S).labelAt_sound filtration (trivInterp S) trivInterp_cost h),
    fun h => ⟨backEdge, .refl _, ⟨h.symm.le, bot_le⟩⟩⟩

end SSA.GradedIteration.Outcomes
