module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Defs

/-! # Closing an operand over its written arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field
open Core Elaboration
variable {n : Nat} {D : TypeModel} {δ : TyEnv n} {i j : Input n}

theorem Formals.locals_eq {xs} (args : Formals xs i j) :
    j.locals = (xs.reverse.map (·.val)) ++ i.locals := by
  induction args with
  | done => rfl
  | bind _ _ ih => simpa [List.reverse_cons, List.map_append, List.append_assoc] using ih

theorem Formals.arity_eq {xs} (args : Formals xs i j) :
    arity i.result = arity j.result + xs.length := by
  induction args with
  | done => rfl
  | bind _ _ ih => simp only [arity, List.length_cons] at *; omega

abbrev Input.Value (i : Input n) (D : TypeModel) (δ : TyEnv n) :=
  letI := D
  Env δ i.ctx → Val δ i.result

/-- Applications consume the arguments in declaration order. Each
argument is pushed at index zero of the open operand environment. -/
def Formals.value {xs} {i j : Input n} : Formals xs i j → j.Value D δ → i.Value D δ
  | .done _, b => b
  | .bind _ rest, b => fun ρ x => letI := D; rest.value b (ρ.push x)

theorem Formals.eval_close {xs F} (args : Formals xs i j) (M : @Model D F) (b : j.Code F) :
    letI := D
    (args.close b).eval M δ = args.value (b.eval M δ) := by
  induction args with
  | done => rfl
  | bind _ _ ih => exact funext fun ρ => funext fun x => congrFun (ih b) (@Env.push _ _ D _ _ _ ρ x)

end Silmaril.Logic.Lem.Directives.Linker.Field
