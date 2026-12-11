module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Pick

/-! # The earlier equation justifies saturation at every type assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
open Core

variable {D : TypeModel} (isa same : Bool) (M : Model (start isa).frag) (δ : TyEnv 1)

/-- The two functionals agree on arbitrary candidate tables. -/
theorem applied :
    (origin isa same).denote ((applyDefs isa).extend M) δ =
      (group _ same).step (m := Id) ((applyDefs isa).extend M) :=
  Proofs.applied isa same δ M

theorem of_equations (N : Interpretation (previous isa).frag)
    (h : N ∈ (Development.definitions (applyDefs isa)).admitted) :
    letI := N.types; (origin isa same).denote N.terms δ = (group _ same).step (m := Id) N.terms := by
  rw [(Development.definitions_iff (applyDefs isa) N).mp h]
  exact applied isa same _ δ

theorem decreases {F : Fragment} (N : Model F) :
    (group F false).Decreases N (measure (rank (δ := δ))).rel :=
  Proofs.decreases δ N

theorem unique (f : Table sig δ Id) :
    (origin isa false).denote ((applyDefs isa).extend M) δ f = f ↔ f = picks false := by
  rw [applied]
  have h := (group _ false).total_of_decreases _ δ (measure rank).wf (decreases δ ((applyDefs isa).extend M))
  exact h.solves_iff.trans (by rw [← h.solves_iff.mp (Proofs.solves false δ _ false (.inl rfl))])

variable (hd : M.reduct (start isa).data = Data.model) (hl : M.reduct (start isa).lists = Lists.model)

include hd hl in
theorem agreement :
    step (origin isa same).bodies ((applyDefs isa).extend M) δ =
      (group _ same).step (m := Id) ((applyDefs isa).extend M) :=
  ((origin isa same).step_eq ((applyDefs isa).extend M) δ hd hl).trans (applied isa same M δ)

def certificate : Descent (origin isa false).bodies ((applyDefs isa).extend M) δ :=
  let test : DecidableRel (measure (rank (δ := δ))).rel := fun x y => inferInstanceAs (Decidable (rank x < rank y))
  ofGroup (agreement isa false M δ hd hl) (measure rank) (test := test) (decreases δ _)

def program : Program (origin isa false) where
  runtime := fun δ => certificate isa (start isa).runtime δ rfl rfl
  generic := fun [_] δ => certificate isa (start isa).model δ rfl rfl

/-- The least saturated graph of the cyclic variant has exactly this
domain, even on a singleton parameter carrier. -/
theorem domain {F : Fragment} (N : Model F) (i : Fin 2) (b : Bool) :
    ((group F true).denote N δ ⟨i,b⟩).Dom ↔ b = true :=
  Proofs.domain δ N i b

theorem separates (x y : (δ 0).carrier) (ne : x ≠ y) :
    let Φ := (origin isa true).denote ((applyDefs isa).extend M) δ
    Φ (picks false) = picks false ∧ Φ (picks true) = picks true ∧
      @picks D δ false ≠ picks true ∧ ¬ ∃ r, WellFounded r ∧ Local Φ r := by
  rw [applied]; exact Proofs.separates δ _ x y ne

include hd hl in
/-- Even the cyclic functional has extensional descent exactly at
singleton carriers. Its saturated group is still partial there. -/
theorem cyclic_iff :
    Nonempty (Descent (origin isa true).bodies ((applyDefs isa).extend M) δ) ↔ Subsingleton (δ 0).carrier :=
  Proofs.cyclic_iff δ _ (agreement isa true M δ hd hl)

include hd hl in
theorem cyclic_solution_iff :
    Nonempty (Solution (origin isa true).bodies ((applyDefs isa).extend M) δ) ↔ Subsingleton (δ 0).carrier :=
  Proofs.cyclic_solution_iff δ _ (agreement isa true M δ hd hl)

theorem no_implementation : ¬ Nonempty (Implementation (previous isa) (origin isa true).bodies) := by
  rintro ⟨q⟩
  have h := (cyclic_solution_iff isa (start isa).runtime (fun _ => ⟨Bool,false⟩) rfl rfl).mp ⟨q.runtime _⟩
  exact Bool.false_ne_true (h.elim false true)

theorem no_program : ¬ Nonempty (Program (origin isa true)) :=
  fun q => no_implementation isa (q.map Program.implementation)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick
