module

/-! # Unary arguments shared by Lem inference and datatype specialization -/

@[expose] public section
namespace Silmaril.Logic.Lem.Core

universe u

/-- Give a one-parameter instantiation a constant argument function. This
lets the kernel reduce substitutions even under the nominal argument binder. -/
def unaryArgs {α : Type u} : {k : Nat} → (Fin k → α) → Fin k → α
  | 1, f => fun _ => f 0
  | _, f => f

@[simp] theorem unaryArgs_eq {α : Type u} {k : Nat} (f : Fin k → α) : unaryArgs f = f := by
  match k with
  | 1 => funext i; rw [show i = 0 by omega]; rfl
  | 0 | _ + 2 => rfl

end Silmaril.Logic.Lem.Core
