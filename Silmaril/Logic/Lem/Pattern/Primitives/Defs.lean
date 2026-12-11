module

public import Silmaril.Logic.Lem.Pattern.Defs

/-! # Primitive operations used in pattern tests and selections -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern

open Core

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n d : Nat} {a b : Ty n} {Γ : Ctx n d}

/-- A field (including a tuple component) is always defined. -/
structure Field (M : Model F) (a b : Ty n) where
  get : Closed F (.arr a b)
  select : Op F a b
  law : ∀ {d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Γ a),
    (select u).eval M δ ρ = get.value M δ (u.eval M δ ρ)

  route? : Option (Route M (.field get)) := none

def Field.view (f : Field M a b) : View M (.field f.get) where
  test := fun _ => .bool true
  select := f.select
  route? := f.route?
  law δ ρ u _ := by rw [f.law δ ρ u]; exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

/-- Literal and nullary constructor patterns compare with the actual closed value. -/
structure Constant (M : Model F) (a : Ty n) where
  value : Closed F a
  route? : Option (Route M (.literal value)) := none
  test : Op F a .bool
  law : ∀ {d} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Γ a),
    (test u).eval M δ ρ = true ↔ u.eval M δ ρ = value.value M δ

def Constant.view (c : Constant M a) : View M (.literal c.value) where
  test := c.test
  route? := c.route?
  select := fun u => u
  law δ ρ u _ := by rw [c.law δ ρ u]; rfl

def Constant.pat (c : Constant M a) : Pat M a := .via c.view .wild

/-- The arity distinguishes a single product argument from multiple arguments. -/
inductive Constructor (M : Model F) (a : Ty n) where
  | constant (c : Constant M a)
  | applied (extraArgs : Nat) (payload : Ty n) (make : Closed F (.arr payload a))
      (view : View M (.ctor make))

def Constructor.arity : Constructor M a → Nat
  | .constant _ => 0
  | .applied k .. => k + 1

namespace Primitives

inductive Sym : Scheme → Type where
  | boolEq (v : Bool) : Sym ⟨0, .arr .bool .bool⟩
  | natEq (k : Nat) : Sym ⟨0, .arr .nat .bool⟩
  | atLeast (k : Nat) : Sym ⟨0, .arr .nat .bool⟩
  | subtract (k : Nat) : Sym ⟨0, .arr .nat .nat⟩
  | empty : Sym ⟨1, .arr (.list (.param 0)) .bool⟩
  | nonempty : Sym ⟨1, .arr (.list (.param 0)) .bool⟩
  | uncons : Sym ⟨1, .arr (.list (.param 0)) (.prod (.param 0) (.list (.param 0)))⟩

def fragment : Fragment := ⟨Sym⟩

def splitList {α : Type} (point : α) : List α → α × List α
  | [] => (point, [])
  | x :: xs => (x, xs)

def model : Model fragment
  | _, .boolEq v, _ => fun (x : Bool) => decide (x = v)
  | _, .natEq k, _ => fun (x : Nat) => decide (x = k)
  | _, .atLeast k, _ => fun (x : Nat) => decide (k ≤ x)
  | _, .subtract k, _ => fun (x : Nat) => x - k
  | _, .empty, _ => List.isEmpty
  | _, .nonempty, _ => fun xs => !(List.isEmpty xs)
  | _, .uncons, δ => splitList (δ 0).point

def boolEq (v : Bool) : Term fragment Γ (.arr .bool .bool) :=
  .global ⟨_, Sym.boolEq v, Fin.elim0⟩

def natEq (k : Nat) : Term fragment Γ (.arr .nat .bool) :=
  .global ⟨_, Sym.natEq k, Fin.elim0⟩

def atLeast (k : Nat) : Term fragment Γ (.arr .nat .bool) :=
  .global ⟨_, Sym.atLeast k, Fin.elim0⟩

def subtract (k : Nat) : Term fragment Γ (.arr .nat .nat) :=
  .global ⟨_, Sym.subtract k, Fin.elim0⟩

def empty (a : Ty n) : Term fragment Γ (.arr (.list a) .bool) :=
  .global ⟨_, Sym.empty, fun _ => a⟩

def nonempty (a : Ty n) : Term fragment Γ (.arr (.list a) .bool) :=
  .global ⟨_, Sym.nonempty, fun _ => a⟩

def uncons (a : Ty n) : Term fragment Γ (.arr (.list a) (.prod a (.list a))) :=
  .global ⟨_, Sym.uncons, fun _ => a⟩

end Primitives

end Silmaril.Logic.Lem.Pattern
