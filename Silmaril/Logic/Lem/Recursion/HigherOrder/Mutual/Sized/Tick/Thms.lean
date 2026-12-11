module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Tables
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Equations

/-! # The two source functionals have different solution sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
open Core

variable (v : header.Index) (δ : TyEnv 1)

theorem runtime_step (V : Hom Numeric.Vector.fragment previous.frag) (loop : Bool)
    (f : Rows (U := previous.types) v δ) :
    letI := previous.types
    step ((origin loop).bodies V v) previous.runtime δ f = next loop v δ f :=
  Proofs.runtime v δ V loop f

theorem generic_step {U : TypeModel} (f : Rows (U := U) v δ) :
    step (bodies false v) (@Elaboration.World.model previous U) δ f = next false v δ f :=
  Proofs.generic v δ false f

theorem unique {U : TypeModel} (f : Rows (U := U) v δ) :
    next false v δ f = f ↔ f = answer v δ := Proofs.unique v δ f

def solution {U : TypeModel} {F : Fragment} {u : Bodies F (header.sig v)} (M : @Model U F)
    (same : ∀ f : Rows (U := U) v δ, step u M δ f = next (U := U) false v δ f) : Solution u M δ :=
  ⟨answer (U := U) v δ, fun f => (iff_of_eq (congrArg (· = f) (same f))).trans (unique v δ f)⟩

def program : Program (origin false) .unit where
  types := types
  vectors := letI := D; vectors.hom
  faithful := letI := D; vectors.agrees
  impl v := {
    runtime := fun δ => solution v δ previous.runtime (runtime_step v δ (letI := D; vectors.hom) false)
    generic := fun [U : TypeModel] δ => solution v δ (@Elaboration.World.model previous U) (generic_step v δ) }

theorem loops (V : Hom Numeric.Vector.fragment previous.frag) (c : Bool) :
    letI := previous.types
    step ((origin true).bodies V v) previous.runtime δ (cyclic v δ c) = cyclic v δ c :=
  (runtime_step v δ V true _).trans (Proofs.loops v δ c)

theorem different : cyclic (U := previous.types) v δ false ≠ cyclic (U := previous.types) v δ true :=
  Proofs.distinct v δ

/-- Even a different choice of vector inclusion cannot justify
publication of the checked nondecreasing group. -/
theorem no_program (T : TypeModel) : ¬ Nonempty (Program (origin true) T) := by
  rintro ⟨p⟩; let δ : TyEnv 1 := fun _ => ⟨Bool, false⟩
  have same (c) := (((p.impl sample).runtime δ).solves_iff _).mp (loops sample δ p.vectors c)
  exact different sample δ ((same false).trans (same true).symm)

def candidate {U : TypeModel} (c : Bool) : @Model U header.fragment :=
  (header.tables (D := U)).symm fun v δ => cyclic (U := U) v δ c

/-- Both candidates satisfy the entire induced equation family. -/
theorem loop_targets (c : Bool) :
    letI := previous.types
    ClosedTargets ((origin true).sides program.vectors) (previous.runtime.sum (candidate (U := previous.types) c)) := by
  let _ := previous.types; apply ((origin true).targets_iff _ _).mpr
  intro v δ; rw [header.table_eq]
  exact loops v δ program.vectors c

theorem different_models : candidate (U := previous.types) false ≠ candidate (U := previous.types) true := by
  intro eq; let δ : TyEnv 1 := fun _ => ⟨Bool, false⟩
  exact different sample δ (congrArg (fun Y => (header.tables (D := previous.types)) Y sample δ) eq)

theorem loop_source (ys : Forest (origin true) types) (c : Bool) :
    letI := D
    ∀ v δ, Equations (origin true) types ys previous.runtime v δ
      (header.tables (Eq.ndrec (motive := fun U => @Model U header.fragment) (candidate c) types) v δ) :=
  ((origin true).runtime_source_iff types program.vectors program.faithful (by rw [on]; rfl) ys _).mpr
    (((origin true).targets_iff _ _).mp (loop_targets c))

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
