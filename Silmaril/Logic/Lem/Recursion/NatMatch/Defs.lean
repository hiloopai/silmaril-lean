module

public import Silmaril.Logic.Lem.Recursion.Spine.Defs

/-! # Curried recursion on a natural number with literal and offset patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

abbrev elt : Ty 1 := .param 0
abbrev op : Ty 1 := .arr elt (.arr elt elt)

abbrev builder : Ty 1 := .arr .nat elt
abbrev combine : Ty 1 := .arr elt (.arr (.list elt) (.list elt))

inductive Kind where
  | repeat | square | generate

def Kind.type : Kind → Ty 1
  | .repeat => .arr .nat (.arr elt (.list elt))
  | .generate => .arr builder (.arr .nat (.list elt))
  | .square => .arr op (.arr elt (.arr elt (.arr .nat elt)))

def Kind.rest : Kind → Ty 1
  | .repeat => .arr elt (.list elt)
  | .generate => .arr builder (.list elt)
  | .square => .arr op (.arr elt (.arr elt elt))

def Kind.index : Kind → Nat
  | .repeat => 0
  | .generate => 1
  | .square => 3

def Kind.arity : Kind → Nat
  | .repeat | .generate => 2
  | .square => 4

def Kind.offset : Kind → Nat
  | .repeat | .generate => 1
  | .square => 2

variable {I : TypeModel} {F : Fragment} {k : Kind} {δ : TyEnv 1}

/-- Fix just the matched input. All other arguments retain their order. -/
def Kind.pin (j : Nat) : (k : Kind) → Val δ k.type → Val δ k.rest
  | .repeat, f => f j
  | .generate, f => fun mk => f mk j
  | .square, f => fun m a b => f m a b j

structure Arms (F : Fragment) (k : Kind) where
  base : Fin k.offset → Term F (one k.type) k.type
  step : Term F ((one .nat).push k.type) k.type

namespace Arms
variable (e : Arms F k) (M : Model F) (δ : TyEnv 1) (f : Val δ k.type)

def small (i : Fin k.offset) : Val δ k.rest :=
  k.pin i ((e.base i).eval M δ ((emptyEnv δ).push f))

def large (j : Nat) : Val δ k.rest :=
  k.pin (j + k.offset) (e.step.eval M δ (((emptyEnv δ).push (a := .nat) j).push f))

/-- These equations use the original typed arms, with the recursive
name bound to the candidate and the offset binder to the remainder. -/
def Solves : Prop :=
  (∀ i : Fin k.offset, k.pin i f = e.small M δ f i) ∧
  ∀ j, k.pin (j + k.offset) f = e.large M δ f j

def Valid (N : Model (F.sum (Spine.decl k.type))) : Prop :=
  ∀ δ, e.Solves (N.reduct Hom.left) δ (N _ (.inr .fresh) δ)

end Arms

/-- No algebraic laws on `mul`. The test comes from the checked body. -/
def square {α : Type} (test : Nat → Bool) (mul : α → α → α) (a b : α) : Nat → α
  | 0 => a
  | 1 => mul a b
  | j + 2 =>
    let n := j + 2
    square test mul (if test n then a else mul a b) (mul b b) (n / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Structural decrease is independent of the interpretation of the
combining operation. Its order matters for the resulting list. -/
def generate {α : Type} (put : α → List α → List α) (mk : Nat → α) : Nat → List α
  | 0 => []
  | j + 1 => put (mk j) (generate put mk j)

inductive Program (F : Fragment) : Kind → Type where
  | repeat : Program F .repeat
  | generate (put : Term F Fin.elim0 combine) : Program F .generate
  | square (test : Term F (one (.nat : Ty 1)) .bool) : Program F .square

def predicate (M : Model F) (δ : TyEnv 1) (test : Term F (one (.nat : Ty 1)) .bool) (n : Nat) : Bool :=
  test.eval M δ ((emptyEnv δ).push (a := .nat) n)

namespace Program

def value (M : Model F) (δ : TyEnv 1) : {k : Kind} → Program F k → Val δ k.type
  | _, .repeat => List.replicate
  | _, .generate put => NatMatch.generate (put.value M δ)
  | _, .square test => NatMatch.square (predicate M δ test)

/-- Compare one unfolding for *arbitrary* recursive oracles, including
ones that violate the equations. This also checks higher-order arguments. -/
def Validates (M : Model F) : {k : Kind} → Program F k → Arms F k → Prop
  | _, .repeat, e => ∀ δ f,
    e.small M δ f ⟨0, by decide⟩ = (fun _ => []) ∧
    ∀ j, e.large M δ f j = fun x => x :: f j x
  | _, .generate put, e => ∀ δ f,
    e.small M δ f ⟨0, by decide⟩ = (fun _ => []) ∧
    ∀ j, e.large M δ f j = fun mk => put.value M δ (mk j) (f mk j)
  | _, .square test, e => ∀ δ f,
    e.small M δ f ⟨0, by decide⟩ = (fun _ a _ => a) ∧
    e.small M δ f ⟨1, by decide⟩ = (fun m a b => m a b) ∧
    ∀ j, e.large M δ f j = fun m a b =>
      f m (if predicate M δ test (j + 2) then a else m a b) (m b b) ((j + 2) / 2)

def table (p : Program F k) (M : Model F) : Model (Spine.decl k.type)
  | _, .fresh, δ => p.value M δ

end Program
end Silmaril.Logic.Lem.Recursion.NatMatch
