module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Flip.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Flip
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Higher-order calls through a preceding polymorphic equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
open Core
open scoped Shallow

variable {D : TypeModel} (t : Surface.Target) (same : Bool) (M : Model (start t).frag) (δ : TyEnv 0)

theorem apply_value (η : TyEnv 2) :
    (applyTerm t).value M η = (fun (f : (η 0).carrier → (η 1).carrier) x => f x) := rfl

/-- Equality of functionals on *all* candidates, before assuming a
recursive equation or a rank. Interpret apply by its checked body. -/
theorem applied : (origin t same).denote ((applyDefs t).extend M) δ = functional same := by
  cases same <;> lem_rfl

/-- Equivalently, assume the earlier defining equation in an independently
chosen model. No condition on the interpretation of flip. -/
theorem of_equations (N : Interpretation (previous t).frag) (h : N ∈ (Development.definitions (applyDefs t)).admitted) :
    letI := N.types
    (origin t same).denote N.terms δ = functional same := by
  rw [(Development.definitions_iff (applyDefs t) N).mp h]
  exact applied t same _ δ

theorem depends : Local (functional false) (measure rank).rel := Proofs.depends

theorem false_solves : (fun _ => false) = functional false (fun _ => false) := by
  funext b; cases b <;> rfl

theorem unique (f : Bool → Bool) :
    f = (origin t false).denote ((applyDefs t).extend M) δ f ↔ f = fun _ => false := by
  rw [applied]
  exact ⟨fun e => depends.unique (measure rank).wf e false_solves, fun e => e.symm ▸ false_solves⟩

/-- Both variants have the same type. With b in place of true the
solutions differ at false. No well-founded order can certify the body. -/
theorem separates :
    let Φ := (origin t true).denote ((applyDefs t).extend M) δ
    (fun _ => false) = Φ (fun _ => false) ∧ Bool.not = Φ Bool.not ∧
      ¬ ∃ r, WellFounded r ∧ Local Φ r :=
  Proofs.separates (applied t true M δ)

/-- Even the original spelling needs the earlier equation. This
well-typed alternative always calls its first argument at the
designated point of the argument carrier. -/
def alternative : Model (previous t).frag :=
  M.sum fun _ c => match c with
  | .fresh => fun η f _ => f (η (0 : Fin 2)).point

theorem alternate : (origin t false).denote (alternative t M) δ = functional true := by
  funext f b; cases b <;> lem_rfl

theorem needs_apply : ¬ ∃ r, WellFounded r ∧ Local ((origin t false).denote (alternative t M) δ) r :=
  (Proofs.separates (alternate t M δ)).2.2

variable (hd : M.reduct (start t).data = Data.model) (hl : M.reduct (start t).lists = Lists.model)

def certificate : Descent (origin t false).body ((applyDefs t).extend M) δ :=
  let test : DecidableRel (measure rank).rel := fun x y => inferInstanceAs (Decidable (rank x < rank y))
  (origin t false).descent ((applyDefs t).extend M) δ hd hl (measure rank) (test := test)
    ((applied t false M δ).symm ▸ depends)

theorem evaluates : (certificate t M δ hd hl).eval = fun _ => false :=
  let h := certificate t M δ hd hl
  (unique t M δ _).mp (((origin t false).solution_iff ((applyDefs t).extend M) δ hd hl h _).mpr rfl)

include hd hl in
theorem determines : Native.Determines (.lam (origin t false).body) ((applyDefs t).extend M) δ (fun _ => false) :=
  evaluates t M δ hd hl ▸ (certificate t M δ hd hl).determines

def program : Program (origin t false) where
  runtime := fun δ => certificate t (start t).runtime δ rfl rfl
  generic := fun [_] δ => certificate t (start t).model δ rfl rfl

theorem no_program : ¬ Nonempty (Program (origin t true)) := by
  rintro ⟨q⟩; let h := q.runtime Fin.elim0
  have eq := (origin t true).step_eq (previous t).runtime Fin.elim0 rfl rfl
  exact (separates t (start t).runtime Fin.elim0).2.2 ⟨_, h.order.wf, eq ▸ h.depends⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
