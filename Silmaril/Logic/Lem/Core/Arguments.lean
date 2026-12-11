module

/-! # Type arguments shared by Lem inference and datatype specialization -/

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

/-- An empty type argument function also needs to reduce beneath a binder.
The chosen constant is never indexed. Positive arities keep the singleton
projection and ordinary indexing used by `unaryArgs`. -/
def nominalArgs {α : Type u} (empty : α) : {k : Nat} → (Fin k → α) → Fin k → α
  | 0, _ => fun _ => empty
  | _ + 1, f => unaryArgs f

@[simp] theorem nominalArgs_eq {α : Type u} {k : Nat} (empty : α) (f : Fin k → α) :
    nominalArgs empty f = f := by
  cases k with
  | zero => funext i; exact i.elim0
  | succ _ => exact unaryArgs_eq f

end Silmaril.Logic.Lem.Core
