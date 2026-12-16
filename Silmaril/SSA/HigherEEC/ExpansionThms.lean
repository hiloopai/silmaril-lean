module

public import Silmaril.SSA.HigherEEC.Symbols
public import Silmaril.SSA.HigherEEC.Sound
import Silmaril.Proofs.SSA.HigherEEC.Expansion

/-! # Exactness of the expansion into ordinary function constants -/

public section

namespace Silmaril.SSA.HigherEEC.Expansion

open CategoryTheory
open _root_.SSA (Sig Distributive ElgotModel)
open _root_.SSA.EEC (Interp Ctx Stoup Val Cmp VTy CTy VEq CEq Side)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)
  {Γ : Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : CTy S.Base}

/-- Compare the actual maps across the type equalities of the embedding. -/
theorem expandV_agrees (a : Val S Γ A) : HEq (run I (expandV a)) (I.interpV a) :=
  (Silmaril.Proofs.SSA.HigherEEC.Expansion.value_agrees I a).heq

theorem expandC_agrees (t : Cmp S Γ Δ P) : HEq (run I (expandC t)) (I.interpC t) :=
  (Silmaril.Proofs.SSA.HigherEEC.Expansion.compute_agrees I t).heq

/-- Structural expansion agrees with embedding a whole source judgment. -/
theorem expandV_eq {K : Constants S} (e : Environment I K) (a : Val S Γ A) :
    run I (expandV a) = eval I e (.value a) :=
  eq_of_heq ((expandV_agrees I a).trans (eval_value I e a).symm)

theorem expandC_eq {K : Constants S} (e : Environment I K) (t : Cmp S Γ Δ P) :
    run I (expandC t) = eval I e (.compute t) :=
  eq_of_heq ((expandC_agrees I t).trans (eval_compute I e t).symm)

theorem expandV_iff (a b : Val S Γ A) :
    run I (expandV a) = run I (expandV b) ↔ I.interpV a = I.interpV b := by
  rw [expandV_eq I (emptyEnv I) a, expandV_eq I (emptyEnv I) b, value_iff]

theorem expandC_iff (t u : Cmp S Γ Δ P) :
    run I (expandC t) = run I (expandC u) ↔ I.interpC t = I.interpC u := by
  rw [expandC_eq I (emptyEnv I) t, expandC_eq I (emptyEnv I) u, compute_iff]

/-- Recover arbitrary closed function environments. -/
theorem run_restore (b : S.Base → V) (e : Environment (ground N b) (Symbol S))
    {X Y : Value S.Base} (t : Code S X Y) :
    run (restore b e) t = eval (ground N b) e t :=
  congrArg (fun e' : Environment (ground N b) (Symbol S) => eval (ground N b) e' t)
    (symbols_restore b e)

omit [MonoidalClosed V] in
theorem ground_eq (J : Interp (bare S) N) : ground (S := S) N J.base = J := by
  cases J
  unfold ground
  congr 1 <;> funext x <;> cases x

variable (N)

theorem run_valid_iff {X Y : Value S.Base} (t u : Code S X Y) :
    (∀ (J : Interp (bare S) N) (e : Environment J (Symbol S)), eval J e t = eval J e u) ↔
      (∀ I : Interp S N, run I t = run I u) := by
  refine ⟨fun h I => h (ground N I.base) (symbols I), fun h J => ?_⟩
  rw [← ground_eq J]; intro e
  exact (run_restore (S := S) J.base e t).symm.trans
    ((h (restore J.base e)).trans (run_restore (S := S) J.base e u))

/-- Validity across all environments is exactly native validity in this closed model. -/
theorem value_valid_iff (a b : Val S Γ A) :
    (∀ (J : Interp (bare S) N) (e : Environment J (Symbol S)),
      eval J e (expandV a) = eval J e (expandV b)) ↔
      (∀ I : Interp S N, I.interpV a = I.interpV b) :=
  (run_valid_iff N _ _).trans (forall_congr' fun I => expandV_iff I a b)

theorem compute_valid_iff (t u : Cmp S Γ Δ P) :
    (∀ (J : Interp (bare S) N) (e : Environment J (Symbol S)),
      eval J e (expandC t) = eval J e (expandC u)) ↔
      (∀ I : Interp S N, I.interpC t = I.interpC u) :=
  (run_valid_iff N _ _).trans (forall_congr' fun I => expandC_iff I t u)

variable {N} (J : Interp (bare S) N) (e : Environment J (Symbol S))

/-- Including the native uniformity rules with syntactically pure state changes. -/
theorem expandV_sound {a b : Val S Γ A} (h : VEq Side.pure a b) :
    eval J e (expandV a) = eval J e (expandV b) :=
  (value_valid_iff N a b).mpr (fun _ => Interp.sound_val_pure h) J e

theorem expandC_sound {t u : Cmp S Γ Δ P} (h : CEq Side.pure t u) :
    eval J e (expandC t) = eval J e (expandC u) :=
  (compute_valid_iff N t u).mpr (fun _ => Interp.sound_cmp_pure h) J e

end Silmaril.SSA.HigherEEC.Expansion
