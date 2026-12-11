module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Source

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Proofs

open Core Library.Structural.Maybe Datatype

variable {w : Elaboration.World} (L : Inputs w) (ok : w.rules.isSome)
  {d} {Γ : Ctx 0 d} (ρ : @Env _ _ w.types Fin.elim0 Γ)

theorem no :
    letI := w.types
    (absent L).eval w.runtime Fin.elim0 ρ = L.view.symm none :=
  L.view.eq_symm_apply.mpr (ToIsabelle.Maybe.installed_none _ _ L.exported L.no.property)

theorem yes :
    letI := w.types
    (present L).eval w.runtime Fin.elim0 ρ = fun x => L.view.symm (some x) :=
  funext fun x => L.view.eq_symm_apply.mpr (congrFun (ToIsabelle.Maybe.installed_some (fun _ => bit) (A := ⟨Bool, ⟨false⟩⟩) (Equiv.refl Bool) L.exported L.yes.property) x)

private theorem pack_no : L.view.symm none = L.valid.make Adapter.anchor (fun _ => bit) 0 (0 : Fin 2) (fun i : Fin 0 => i.elim0) :=
  (L.view.eq_symm_apply.mpr (ToIsabelle.Maybe.make_none ..)).symm

private theorem pack_yes (x : Bool) : L.view.symm (some x) = L.valid.make Adapter.anchor (fun _ => bit) 0 (1 : Fin 2) (fun _ => x) :=
  (L.view.eq_symm_apply.mpr (ToIsabelle.Maybe.make_some ..)).symm

private theorem test (i : Fin 2) :
    letI := w.types
    (hit L i).eval w.runtime Fin.elim0 ρ = L.valid.test Adapter.anchor (fun _ => bit) 0 i := by
  let _ := w.types
  unfold hit Group.useOp; erw [Term.eval_map, L.ops.agrees]; rfl

private theorem select :
    letI := w.types
    (payload L).eval w.runtime Fin.elim0 ρ = fun x => L.valid.select Adapter.anchor (fun _ => bit) 0 (1 : Fin 2) x (0 : Fin 1) := by
  let _ := w.types
  unfold payload Group.useOp; erw [Term.eval_map, L.ops.agrees]; rfl

include ok in
theorem choice {a} (x : Term w.frag Γ opt) (n j : Term w.frag Γ a) :
    letI := w.types
    (choose L x n j).eval w.runtime Fin.elim0 ρ =
      if (L.view (x.eval w.runtime Fin.elim0 ρ)).isSome then j.eval w.runtime Fin.elim0 ρ else n.eval w.runtime Fin.elim0 ρ := by
  simp only [choose, Term.eval, test, Term.eval_map, w.dataLaw ok]
  let _ := w.types
  obtain ⟨o, h⟩ := L.view.symm.surjective (x.eval w.runtime Fin.elim0 ρ)
  rw [← h, L.view.apply_symm_apply]
  cases o <;> simp only [pack_no, pack_yes] <;> erw [L.valid.test_make, L.valid.test_make] <;> rfl

include ok in
theorem cases_eq (a : Ty 0) :
    letI := w.types
    (caseOp L a).eval w.runtime Fin.elim0 ρ = fun n f x => (L.view x).elim n f := by
  let _ := w.types
  funext n f x
  simp only [caseOp, Term.eval]; erw [choice L ok]
  simp only [Term.eval, select]
  change (if (L.view x).isSome then f (L.valid.select Adapter.anchor (fun _ => bit) 0 (1 : Fin 2) x (0 : Fin 1)) else n) = _
  obtain ⟨o, rfl⟩ := L.view.symm.surjective x
  rw [L.view.apply_symm_apply]; cases o
  · rfl
  · rw [pack_yes]; erw [L.valid.select_make]; rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Proofs
