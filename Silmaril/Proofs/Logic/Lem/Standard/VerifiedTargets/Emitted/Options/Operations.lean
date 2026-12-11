module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Source
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Options

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Proofs

open Core HOL4.FromLem.Basic.Lowering.Comparator
open Classes.Dictionary

variable {w : Elaboration.World} (L : Inputs w) (ok : w.rules.isSome)

include ok in
private theorem cmp (neg : Bool) :
    letI := w.types
    (candidate opt w L.equality neg true).value w.runtime Fin.elim0 =
      (fun x y => if neg then !(L.view x == L.view y) else L.view x == L.view y) := by
  let _ := w.types
  have p := project_pack w.runtime Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
    w.data (w.dataLaw ok) (ts := fun _ : Fin 2 => (scheme opt).body)
    (fun i => method opt w L.equality (i == 1)) (if neg then 1 else 0)
  have m : (candidate opt w L.equality neg true).value w.runtime Fin.elim0 =
      (method opt w L.equality neg).value w.runtime Fin.elim0 := by cases neg <;> exact p
  rw [m]
  funext x y
  let u : Bool := (HOL4.FromLem.Basic.structural (w := w.frame) L.equality opt).value w.runtime Fin.elim0 x y
  have law : u = (L.view x == L.view y) := Bool.eq_iff_iff.mpr
    ((HOL4.FromLem.Basic.structural_true L.realized L.found _ _ x y).trans
      (beq_iff_eq.trans L.view.injective.eq_iff).symm)
  cases neg
  · exact law
  · change ((Data.cond .bool).map w.data).value w.runtime Fin.elim0 u false true = !(L.view x == L.view y)
    simp only [Term.value, Term.eval_map, w.dataLaw ok, ← law]
    cases u <;> rfl

include ok in
theorem source_law (x : Ref fragment 0) :
    letI := w.types
    (source L x).value w.runtime Fin.elim0 = x.eval (model L.view) Fin.elim0 := by
  let _ := w.types
  obtain ⟨_, ⟨o⟩, σ⟩ := x
  cases o with
  | absent => exact no L _
  | present => exact yes L _
  | neg => exact Boolean.realizes w ok (Boolean.ref .neg)
  | id => rfl
  | equiv =>
    have p := project_pack w.runtime Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
      w.data (w.dataLaw ok) (ts := fun _ : Fin 2 => .arr .bool bb) (boolMethod w) 0
    exact p.trans (Boolean.realizes w ok (Boolean.ref (.bin .equiv)))
  | eq => exact cmp L ok false
  | ne => exact cmp L ok true
  | cases => exact cases_eq L ok _ .bool
  | isJust | isNothing =>
    funext x
    simp only [source, Term.value, Term.eval]; erw [choice L ok]
    first
      | change (if (L.view x).isSome then true else false) = (L.view x).isSome
      | change (if (L.view x).isSome then false else true) = (L.view x).isNone
    cases L.view x <;> rfl
  | first =>
    funext x d f
    simp only [source, Term.value, Term.eval]; erw [cases_eq L ok]; rfl
  | map =>
    funext f x
    simp only [source, Term.value, Term.eval]; erw [cases_eq L ok, no]
    simp only [yes]
    change (L.view x).elim (L.view.symm none) (fun y => L.view.symm (some (f y))) = L.view.symm ((L.view x).map f)
    cases L.view x <;> rfl
  | bind =>
    funext x f
    simp only [source, Term.value, Term.eval]; erw [cases_eq L ok, no]
    change (L.view x).elim (L.view.symm none) f = L.view.symm ((L.view x).bind (L.view ∘ f))
    cases L.view x with
    | none => rfl
    | some a => exact (L.view.symm_apply_apply (f a)).symm

theorem native_law {D : TypeModel} (e : @Val _ D Fin.elim0 opt ≃ Option Bool) (isa : Bool) (x : Ref fragment 0) :
    (native isa x).value (model e) Fin.elim0 = x.eval (model e) Fin.elim0 := by
  obtain ⟨_, ⟨o⟩, σ⟩ := x
  cases isa <;> cases o <;> try rfl
  · funext v
    change (!(e v == e (e.symm none))) = (e v).isSome
    rw [e.apply_symm_apply]; cases e v <;> rfl
  · funext v
    change (e v == e (e.symm none)) = (e v).isNone
    rw [e.apply_symm_apply]; cases e v <;> rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Proofs
