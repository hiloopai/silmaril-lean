module

public import Silmaril.SSA.IndexedLambdaSSA.Expansion.Thms

/-!
# Interpreting written λSSA without lowering

New Silmaril semantics for Jad Ghalayini and Neel Krishnaswami's
calculus. The same interpreter runs on stateful outcome relations and
weak interaction trees. Neither interpreter needs binary syntax.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {M : Type v → Type w} {A : Type v} {p : Profile}

abbrev Jump (α : Type v) := Nat × Value α

/-- The block callback closes over the input environment of the CFG.
Its only new argument is the payload of the most recent jump. -/
structure Operations (Φ : Type u) (α : Type v) (M : Type v → Type w) where
  ret {A : Type v} : A → M A
  thenDo {A : Type v} : M (Value α) → (Value α → M A) → M A
  stuck {A : Type v} : M A
  call : Φ → Value α → M (Value α)
  graph {b : Nat} : M (Jump α) → (Fin b → Value α → M (Jump α)) → M (Jump α)

namespace Operations

variable (o : Operations Φ α M)

def pair (a b : M (Value α)) : M (Value α) :=
  o.thenDo a fun x => o.thenDo b fun y => o.ret (.pair x y)

def unpack (k : Value α → Value α → M A) : Value α → M A
  | .pair x y => k x y
  | _ => o.stuck

def branch (l r : Value α → M A) : Value α → M A
  | .inl x => l x
  | .inr y => r y
  | _ => o.stuck

/-- Inspect only the runtime tag. No temporary variable is bound.
The last alternative has no extra left wrapper. -/
def select : {n : Nat} → (Fin n → Value α → M A) → Value α → M A
  | 0, _ => fun _ => o.stuck
  | 1, k => k 0
  | _ + 2, k => o.branch (k 0) (select (fun i => k i.succ))

def project {n : Nat} (i : Fin n) (a : M (Value α)) : M (Value α) :=
  field (fun x => o.thenDo x (o.unpack fun l _ => o.ret l))
    (fun x => o.thenDo x (o.unpack fun _ r => o.ret r)) i a

def inject {n : Nat} (i : Fin n) (a : M (Value α)) : M (Value α) :=
  tag (fun x => o.thenDo x fun v => o.ret (.inl v))
    (fun x => o.thenDo x fun v => o.ret (.inr v)) i a

/-- Evaluate fields in enumeration order. Projection evaluates the
whole operand and only checks pair shapes along the selected path. -/
def expr (env : Env α) : Expr p Φ → M (Value α)
  | .var i => o.ret (env i)
  | .op f a => o.thenDo (expr env a) (o.call f)
  | .let₁ a b => o.thenDo (expr env a) fun x => expr (extend env x) b
  | .tuple _ args => IndexedProducts.fold (o.ret .unit) o.pair (fun i => expr env (args i))
  | .get _ i a => o.project i (expr env a)
  | .split _ a b => o.thenDo (expr env a) (o.unpack fun x y => expr (extend (extend env x) y) b)
  | .inj _ i a => o.inject i (expr env a)
  | .matchSum _ a arms => o.thenDo (expr env a) (o.select fun i x => expr (extend env x) (arms i))

/-- Interpret each child in its lexical scope. Even a zero-arm switch
first evaluates its scrutinee. No private block is added here. -/
def region (env : Env α) : Region p Φ → M (Jump α)
  | .br i a => o.thenDo (o.expr env a) fun x => o.ret (i, x)
  | .let₁ a b => o.thenDo (o.expr env a) fun x => region (extend env x) b
  | .split _ a b => o.thenDo (o.expr env a) (o.unpack fun x y => region (extend (extend env x) y) b)
  | .matchSum _ a arms => o.thenDo (o.expr env a) (o.select fun i x => region (extend env x) (arms i))
  | .cfg e _ rows => o.graph (region env e) fun i x => region (extend env x) (rows i)

end Operations
end Silmaril.SSA.IndexedLambdaSSA.Nested
