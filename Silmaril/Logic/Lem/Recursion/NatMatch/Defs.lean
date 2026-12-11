module

public import Silmaril.Logic.Lem.Recursion.Spine.Defs
public import Silmaril.Logic.Lem.Recursion.NatMatch.Program

/-! # Curried recursion on a natural number with literal and offset patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core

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

namespace Program

/-- Transport the inputs of the installed program along later definitions. -/
def map {G : Fragment} (f : Hom F G) : {k : Kind} → Program F k → Program G k
  | _, .repeat => .repeat
  | _, .generate put => .generate (put.map f)
  | _, .square test => .square (test.map f)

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

/-- A named program in the designated runtime of the final world. -/
structure Installed (w : Elaboration.World) (key : Elaboration.Key) (k : Kind) where
  sym : w.frag.Const ⟨1,k.type⟩
  program : Program w.frag k
  found : w.lookup key = some ⟨_,sym⟩
  equation : ∀ δ, w.runtime _ sym δ = @Program.value w.types _ w.runtime δ k program

end Silmaril.Logic.Lem.Recursion.NatMatch
