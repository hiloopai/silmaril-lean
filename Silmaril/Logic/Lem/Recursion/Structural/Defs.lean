module

public import Silmaril.Logic.Lem.Recursion.Defs

/-! # Decidable structural admission after scope and type checking -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable [TypeModel] {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {a b : Ty n}

/-- Only a bare variable marked as a strict subterm qualifies. -/
def smallerArg (small : Fin d → Bool) : Term F Γ a → Bool
  | .var i => small i
  | _ => false

/-- Check both branches. Binding a call result shifts the existing marks.
The result itself has no known size bound. -/
def Body.structural {d : Nat} {Γ : Ctx n d} {b : Ty n} (small : Fin d → Bool) :
    Body F S Γ b → Bool
  | .ret _ => true
  | .branch _ yes no => yes.structural small && no.structural small
  | .call _ arg next => smallerArg small arg && next.structural (Fin.cases false small)

def Rules.structural : Rules F S a b → Bool
  | .plain t => t.structural (fun _ => false)
  | .nat z s => z.structural Fin.elim0 && s.structural (fun _ => true)
  | .list z c => z.structural Fin.elim0 && c.structural (fun i => i == 0)

def Group.structural (g : Group F S) : Bool :=
  decide (∀ i, (g.rules i).structural = true)

/-- Shared measure for all members, at every type assignment. -/
def argSize (δ : TyEnv n) : (a : Ty n) → Val δ a → Nat
  | .nat, x => x
  | .list _, xs => List.length xs
  | _, _ => 0

def rank {δ : TyEnv n} (x : Key S δ) : Nat := argSize δ (S.dom x.1) x.2

/-- All possible callees, including both sides of every conditional. -/
def Body.callees {d : Nat} {Γ : Ctx n d} {b : Ty n} : Body F S Γ b → List (Fin k)
  | .ret _ => []
  | .branch _ t f => t.callees ++ f.callees
  | .call i _ next => i :: next.callees

/-- A member that splits its argument has priority zero. Helpers
may forward the input to any splitter or to an earlier helper. -/
def Rules.priority (i : Fin k) : Rules F S a b → Nat
  | .plain _ => i.val + 1
  | .nat .. | .list .. => 0

def Group.priority (g : Group F S) (i : Fin k) := (g.rules i).priority i

/-- In a plain clause the only mark denotes the original input.
Recursive answers introduced by a call never inherit that mark. -/
def Rules.forwards (g : Group F S) (i : Fin k) : Rules F S a b → Bool
  | .plain t => t.structural (fun _ => true) && t.callees.all (fun j => g.priority j < i.val + 1)
  | .nat .. | .list .. => false

def Group.ranked (g : Group F S) : Bool :=
  decide (∀ i, ((g.rules i).structural || (g.rules i).forwards g i) = true)

/-- A strict subterm permits a jump to any member. Between such
steps only the bounded priority can decrease. -/
def Group.height (g : Group F S) {δ : TyEnv n} (x : Key S δ) : Nat :=
  (k + 1) * rank x + g.priority x.1

end Silmaril.Logic.Lem.Recursion
