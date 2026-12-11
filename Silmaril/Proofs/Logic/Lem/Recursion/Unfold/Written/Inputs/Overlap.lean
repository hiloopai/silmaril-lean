module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
open Elaboration Reconstruction
open Source.Written (decl)
open Source.Written.Curried (singleton)
variable {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication} {t : Surface.Target}
  {e : Extension w v} {plan : Whole.Plan d}

private noncomputable def first {span ts b} (p : Whole.Plan (decl span ts [b])) : Whole.Context :=
  let z := p (0 : Fin 1)
  z.context (Classical.choice z.populated)

theorem disjoint (a : Source.Written.Curried.all t e s d pub plan) (u : Contract t e s d pub plan) : False := by
  cases u with
  | guarded _ h rule =>
    generalize Library.Lists.Unfoldr.publication = output at a
    generalize eq : Source.Written.Curried.singleton _ (context h) = other at a
    rcases a with a | a | a
    · cases a with
      | install _ js =>
        obtain ⟨_, _, _, two, _⟩ := h.src.formals
        obtain ⟨_, _, one⟩ := (js ⟨0, by simp⟩).rhs.unary
        cases two.symm.trans one
    · cases a
      have bad := congrArg (fun p => (first p).params.length) eq
      cases bad
    · cases a with
      | rows _ active rule q r =>
        have bad := congrArg (fun p => (first p).locals) eq
        rename_i pre ps a d T
        change names = pre ++ q.formals at bad
        obtain ⟨n, f, x, head, _, name, _⟩ := h.src.formals
        obtain ⟨_, args, eq, argsEq⟩ := q.original
        have tail := (Surface.BindingHead.function.inj (head.symm.trans eq)).2
        subst args
        have size : q.formals.length = 2 := by
          cases hf : Spine.binder f <;> cases hx : Spine.binder x <;> simp [hf, hx] at argsEq
          rw [← argsEq]; rfl
        have preLen : pre.length = 1 := by
          have := congrArg List.length bad; simp [names, size] at this; omega
        obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp preLen
        have distinct := q.distinct
        have order : ["f", "unfoldr"] = q.formals := (List.cons.inj bad).2
        simp [Source.name, head, name, ← order] at distinct

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
