module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Proofs

open Core Recursion.Spine.Ordered Classes.Examples
open scoped Shallow

theorem unique {α : Type} (both : Bool → Bool → Bool) (f g : Comparator α)
    (hf : Clauses both f) (hg : Clauses both g) : f = g := by
  funext cmp xs ys
  obtain ⟨fn, fr, fl, fc⟩ := hf cmp
  obtain ⟨gn, gr, gl, gc⟩ := hg cmp
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [fn, gn, fr, gr]
  | cons x xs ih => cases ys <;> simp only [fl, gl, fc, gc, ih]

variable (isa : Bool) (a : Ty 0)

theorem source_and :
    letI := (world isa).types
    (andRef isa).eval (world isa).runtime Fin.elim0 = Bool.and := by
  funext x y
  cases isa <;> cases x <;> cases y <;> lem_rfl

theorem source_list :
    letI := (world isa).types
    (listRef isa a).eval (world isa).runtime Fin.elim0 = @listEqualBy (Val Fin.elim0 a) := by
  let _ := (world isa).types
  let δ : TyEnv 1 := fun _ => a.denote Fin.elim0
  have h := (listRef isa a).eval_term rfl (world isa).runtime Fin.elim0 (Γ := Fin.elim0) (fun i => i.elim0)
  exact eq_of_heq (h.trans ((import_value (Compare.value isa) δ).trans (heq_of_eq (Compare.linked isa δ))))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Comparison.Proofs
