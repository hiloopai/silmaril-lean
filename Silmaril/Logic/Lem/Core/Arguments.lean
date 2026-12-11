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

/-- Tabulate a positive vector from left to right. Stop at a constant
function for the final slot so this also agrees with `args₂`. -/
def positiveArgs {α : Type u} : {k : Nat} → (Fin (k+1) → α) → Fin (k+1) → α
  | 0, f => fun _ => f 0
  | _+1, f => Fin.cases (f 0) (positiveArgs fun i => f i.succ)

theorem positiveArgs_eq {α : Type u} {k : Nat} (f : Fin (k+1) → α) : positiveArgs f = f := by
  induction k with
  | zero => exact unaryArgs_eq f
  | succ k ih => rw [positiveArgs, ih]; funext i; exact Fin.cases rfl (fun _ => rfl) i

/-- After mapping an argument vector, expose the mapped values outside
the index binder. Empty and singleton functions already reduce there. -/
def mappedArgs {α : Type u} : {k : Nat} → (Fin k → α) → Fin k → α
  | 0, f => f
  | 1, f => f
  | _+2, f => positiveArgs f

theorem mappedArgs_eq {α : Type u} {k : Nat} (f : Fin k → α) : mappedArgs f = f := by
  match k with
  | 0 | 1 => rfl
  | _+2 => exact positiveArgs_eq f

/-- An empty type argument function needs a constant independent of
the enclosing profile. No input can select this value. -/
def nominalArgs {α : Type u} (empty : α) : {k : Nat} → (Fin k → α) → Fin k → α
  | 0, _ => fun _ => empty
  | _+1, f => positiveArgs f

@[simp] theorem nominalArgs_eq {α : Type u} {k : Nat} (empty : α) (f : Fin k → α) :
    nominalArgs empty f = f := by
  cases k with
  | zero => funext i; exact i.elim0
  | succ _ => exact positiveArgs_eq f

end Silmaril.Logic.Lem.Core
