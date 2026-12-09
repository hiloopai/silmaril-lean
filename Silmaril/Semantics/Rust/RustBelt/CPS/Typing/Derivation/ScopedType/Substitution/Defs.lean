module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Lifetime
open OwnedDerivation (LifetimeRef)

/-- Replace each source index by a target index or a fixed lifetime. -/
abbrev LifetimeSubstitution (source target : Nat) := Fin source → LifetimeRef target

def LifetimeSubstitution.apply {source target : Nat} (σ : LifetimeSubstitution source target) :
    LifetimeRef source → LifetimeRef target
  | .fixed κ => .fixed κ
  | .bound i => σ i

def LifetimeSubstitution.rename {source target : Nat} (rename : Fin source → Fin target) :
    LifetimeSubstitution source target :=
  fun i => .bound (rename i)

def LifetimeSubstitution.weaken {scope : Nat} (binders : Nat) : LifetimeRef scope → LifetimeRef (scope + binders)
  | .fixed κ => .fixed κ
  | .bound i => .bound (i.castAdd binders)

/-- The ambient indices are substituted and weakened. Appended bound
indices still refer to the corresponding newly bound lifetime. -/
def LifetimeSubstitution.lift {source target : Nat}
    (σ : LifetimeSubstitution source target) (binders : Nat) :
    LifetimeSubstitution (source + binders) (target + binders) :=
  fun i => if ambient : i.val < source then LifetimeSubstitution.weaken binders (σ ⟨i.val, ambient⟩)
    else .bound ⟨target + (i.val - source), by have := i.isLt; omega⟩

def LifetimeSubstitution.environment {source target : Nat}
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) : Vector Lft source :=
  Vector.ofFn (fun i => LifetimeRef.resolve env (σ i))

def LifetimeSubstitution.edges {source target : Nat} (σ : LifetimeSubstitution source target)
    (edges : List (LifetimeRef source × LifetimeRef source)) : List (LifetimeRef target × LifetimeRef target) :=
  edges.map (fun (a, b) => (σ.apply a, σ.apply b))

mutual
  def ScopedType.subst {source target : Nat} (σ : LifetimeSubstitution source target) :
      ScopedType source → ScopedType target
    | .data body => .data (body.mapLifetime σ.apply)
    | .function binders args result declared =>
      let lifted := σ.lift binders
      .function binders (args.subst lifted) (result.subst lifted) (lifted.edges declared)

  def ScopedArguments.subst {source target arity : Nat} (σ : LifetimeSubstitution source target) :
      ScopedArguments source arity → ScopedArguments target arity
    | .nil => .nil
    | .push args ty => .push (args.subst σ) (ty.subst σ)
end

/-- Preserve the source order and arity when attaching an instantiated payload to each slot. -/
def ScopedArguments.toVector {scope arity : Nat} :
    ScopedArguments scope arity → Vector (ScopedType scope) arity
  | .nil => #v[]
  | .push args ty => args.toVector.push ty

/-- A recursive callable head with heterogeneous boxed arguments and result.
The ambient vector is captured and the trailing lifetime positions are selected at the call. -/
structure RecursiveCallable (arity : Nat) where
  scope : Nat
  ambient : Vector Lft scope
  binders : Nat
  inputs : ScopedArguments (scope + binders) arity
  result : ScopedType (scope + binders)
  declared : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))

/-- Close the surrounding and selected lifetime positions together. Substitution
into a nested callable still lifts across its own binder. -/
def RecursiveCallable.close {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) : LifetimeSubstitution (signature.scope + signature.binders) 0 :=
  fun i => .fixed ((signature.ambient ++ selected).get i)

def RecursiveCallable.declaredAt {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) : ExternalCtx :=
  let resolve := LifetimeRef.resolve (#v[] : Vector Lft 0)
  ((signature.close selected).edges signature.declared).map (fun (a, b) => (resolve a, resolve b))

/-- A closed lifetime payload with its original recursive type binder.
A nested callable can still bind its own lifetime parameters. -/
structure ScopedPayload where
  {arity : Nat}
  head : RecursiveCallable arity
  type : ScopedType 0

def ScopedPayload.width (payload : ScopedPayload) : Nat := payload.type.width 1

def ScopedPayload.requirements (payload : ScopedPayload) : TypeRequirements :=
  payload.type.requirements #v[] ⟨[], []⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
