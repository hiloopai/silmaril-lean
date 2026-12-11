module

public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Linked recursive Lem functions

Group members share type parameters. Each has its own argument and result
type. Only the call node sees the group. A continuation binds the result at
index zero, so subsequent tests and calls may depend on earlier results.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

structure Signature (n k : Nat) where
  dom : Fin k → Ty n
  cod : Fin k → Ty n

variable [TypeModel] {n k d : Nat} {F : Fragment} {S : Signature n k} {δ : TyEnv n}
  {Γ : Ctx n d} {a b : Ty n}

abbrev Key (S : Signature n k) (δ : TyEnv n) := Σ i, Val δ (S.dom i)

abbrev Result (x : Key S δ) := Val δ (S.cod x.1)

abbrev Table (S : Signature n k) (δ : TyEnv n) (m : Type → Type) :=
  (x : Key S δ) → m (Result x)

inductive Body (F : Fragment) (S : Signature n k) : {d : Nat} → Ctx n d → Ty n → Type where
  | ret {d : Nat} {Γ : Ctx n d} {b : Ty n} (t : Term F Γ b) : Body F S Γ b
  | branch {d : Nat} {Γ : Ctx n d} {b : Ty n} (p : Term F Γ .bool)
      (yes no : Body F S Γ b) : Body F S Γ b
  | call {d : Nat} {Γ : Ctx n d} {b : Ty n} (i : Fin k) (arg : Term F Γ (S.dom i))
      (next : Body F S (Γ.push (S.cod i)) b) : Body F S Γ b

def Body.tail (i : Fin k) (arg : Term F Γ (S.dom i)) : Body F S Γ (S.cod i) :=
  .call i arg (.ret (.var 0))

variable {m : Type → Type} [Monad m]

/-- One unfolding, interpreting calls in the given table. -/
def Body.run (M : Model F) (f : Table S δ m) {d : Nat} {Γ : Ctx n d} {b : Ty n} :
    Body F S Γ b → Env δ Γ → m (Val δ b)
  | .ret t, ρ => pure (t.eval M δ ρ)
  | .branch p yes no, ρ =>
      if (show Bool from p.eval M δ ρ) then yes.run M f ρ else no.run M f ρ
  | .call i arg next, ρ =>
      f ⟨i, arg.eval M δ ρ⟩ >>= fun v => next.run M f (ρ.push v)

/-- A sufficient decrease test. It checks the selected branch and every
possible answer to a call, always relative to the original caller. -/
def Body.calls (M : Model F) (P : Key S δ → Prop) {d : Nat} {Γ : Ctx n d} {b : Ty n} :
    Body F S Γ b → Env δ Γ → Prop
  | .ret _, _ => True
  | .branch p yes no, ρ =>
      if (show Bool from p.eval M δ ρ) then yes.calls M P ρ else no.calls M P ρ
  | .call i arg next, ρ =>
      P ⟨i, arg.eval M δ ρ⟩ ∧ ∀ v, next.calls M P (ρ.push v)

abbrev one (a : Ty n) : Ctx n 1 := Ctx.push Fin.elim0 a

def emptyEnv (δ : TyEnv n) : Env δ Fin.elim0 := fun i => i.elim0

/-- Disjoint, exhaustive clauses. The successor binder is the predecessor.
In the cons clause index zero is the tail and index one is the head. -/
inductive Rules (F : Fragment) (S : Signature n k) : Ty n → Ty n → Type where
  | plain {a b : Ty n} (body : Body F S (one a) b) : Rules F S a b
  | nat {b : Ty n} (zero : Body F S Fin.elim0 b) (succ : Body F S (one .nat) b) : Rules F S .nat b
  | list {a b : Ty n} (nil : Body F S Fin.elim0 b) (cons : Body F S ((one a).push (.list a)) b) :
      Rules F S (.list a) b

structure Group (F : Fragment) (S : Signature n k) where
  rules : ∀ i, Rules F S (S.dom i) (S.cod i)

/-- Primitives used to reify clause patterns and conditionals. -/
def builtins := Data.fragment.sum Lists.fragment

def builtinModel : Model builtins := Data.model.sum Lists.model

/-- The left-hand argument and right-hand body share the pattern variables. -/
structure Clause (F : Fragment) (S : Signature n k) (a b : Ty n) where
  depth : Nat
  ctx : Ctx n depth
  pattern : Term builtins ctx a
  body : Body F S ctx b

namespace Clause

def plain (t : Body F S (one a) b) : Clause F S a b :=
  ⟨_, _, .var 0, t⟩

def zero (t : Body F S Fin.elim0 b) : Clause F S .nat b :=
  ⟨_, _, (Data.numeral 0).map Hom.left, t⟩

def succ (t : Body F S (one .nat) b) : Clause F S .nat b :=
  ⟨_, _, .app (Data.succ.map Hom.left) (.var 0), t⟩

def nil (t : Body F S Fin.elim0 b) : Clause F S (.list a) b :=
  ⟨_, _, (Lists.nil a).map Hom.right, t⟩

def cons (t : Body F S ((one a).push (.list a)) b) : Clause F S (.list a) b :=
  ⟨_, _, .app (.app ((Lists.cons a).map Hom.right) (.var 1)) (.var 0), t⟩

end Clause

def Rules.clauses : Rules F S a b → List (Clause F S a b)
  | .plain t => [.plain t]
  | .nat z s => [.zero z, .succ s]
  | .list z c => [.nil z, .cons c]

structure Frame (F : Fragment) (S : Signature n k) (δ : TyEnv n) (a b : Ty n)
    extends Clause F S a b where
  env : Env δ ctx

def Rules.select (δ : TyEnv n) {a b : Ty n} :
    Rules F S a b → Val δ a → Frame F S δ a b
  | .plain t, x => ⟨.plain t, (emptyEnv δ).push x⟩
  | .nat z _, Nat.zero => ⟨.zero z, emptyEnv δ⟩
  | .nat _ s, Nat.succ j => ⟨.succ s, (emptyEnv δ).push j⟩
  | .list z _, [] => ⟨.nil z, emptyEnv δ⟩
  | .list _ c, x :: xs => ⟨.cons c, ((emptyEnv δ).push x).push xs⟩

def Group.frame (g : Group F S) (x : Key S δ) : Frame F S δ (S.dom x.1) (S.cod x.1) :=
  (g.rules x.1).select δ x.2

def Group.step (g : Group F S) (M : Model F) (f : Table S δ m) : Table S δ m :=
  fun x => (g.frame x).body.run M f (g.frame x).env

/-- Fuel bounds call stack depth. Sibling calls get the same remaining budget. -/
def Group.eval (g : Group F S) (M : Model F) (δ : TyEnv n) : Nat → Table S δ Option
  | 0 => fun _ => none
  | depth + 1 => g.step M (g.eval M δ depth)

def Group.Decreases (g : Group F S) (M : Model F) (r : Key S δ → Key S δ → Prop) : Prop :=
  ∀ x, (g.frame x).body.calls M (fun y => r y x) (g.frame x).env

def Group.Solves (g : Group F S) (M : Model F) (f : Table S δ Id) : Prop :=
  g.step M f = f

end Silmaril.Logic.Lem.Recursion
