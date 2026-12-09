module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeRef.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Contractive.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed
open OwnedDerivation (LifetimeRef)

mutual
  /-- A type body with one open recursive type variable and `scope`
  lifetime positions. A callable appends its binders to the outer
  positions when scoping its edge list, arguments and result. -/
  inductive ScopedType : Nat → Type where
    | data {scope : Nat} (body : RecursiveBody (LifetimeRef scope)) : ScopedType scope
    | function {scope arity : Nat} (binders : Nat)
        (args : ScopedArguments (scope + binders) arity) (result : ScopedType (scope + binders))
        (declared : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders)) := []) :
        ScopedType scope

  /-- The CPS vector's arity and order are part of the signature syntax. -/
  inductive ScopedArguments : Nat → Nat → Type where
    | nil {scope : Nat} : ScopedArguments scope 0
    | push {scope arity : Nat} (args : ScopedArguments scope arity) (ty : ScopedType scope) :
        ScopedArguments scope (arity + 1)
end

abbrev TypeRequirements := RecursiveBody.Requirements

/-- A callable value occupies one cell, even when one of its boxed
positions has the open recursive type. -/
def ScopedType.width {scope : Nat} (selfWidth : Nat) : ScopedType scope → Nat
  | .data body => body.width selfWidth
  | .function .. => 1

def ScopedType.requirements {scope : Nat} (env : Vector Lft scope) (self : TypeRequirements) :
    ScopedType scope → TypeRequirements
  | .data body => (body.mapLifetime (LifetimeRef.resolve env)).requirements self
  | .function .. => ⟨[], []⟩

def ScopedArguments.requirements {scope arity : Nat} (env : Vector Lft scope) (self : TypeRequirements) :
    ScopedArguments scope arity → TypeRequirements
  | .nil => ⟨[], []⟩
  | .push args ty =>
    let earlier := args.requirements env self
    let last := ty.requirements env self
    ⟨earlier.lifetimes ++ last.lifetimes, earlier.external ++ last.external⟩

/-- Frozen [`FP_wf`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L11-16)
for an already selected ambient and local lifetime vector. -/
def scopedFunctionExternal {scope arity : Nat} (env : Vector Lft scope) (self : TypeRequirements)
    (args : ScopedArguments scope arity) (result : ScopedType scope)
    (declared : List (LifetimeRef scope × LifetimeRef scope)) (call : Lft) : ExternalCtx :=
  let resolve := LifetimeRef.resolve env
  let inputs := args.requirements env self
  let output := result.requirements env self
  declared.map (fun (a, b) => (resolve a, resolve b)) ++ inputs.external ++
    inputs.lifetimes.map (fun κ => (call, κ)) ++ output.external ++ output.lifetimes.map (fun κ => (call, κ))

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def ScopedType.interp {scope : Nat} (env : Vector Lft scope)
      (metadata : TypeRequirements) (self : PackedType GF) : ScopedType scope → PackedType GF
    | .data body => (body.mapLifetime (LifetimeRef.resolve env)).interp self
    | .function binders args result declared =>
      packedFunction (fun localLfts : Vector Lft binders =>
        let extended := env ++ localLfts
        ⟨scopedFunctionExternal extended metadata args result declared,
          args.interp extended metadata self, result.interp extended metadata self⟩)

  noncomputable def ScopedArguments.interp {scope arity : Nat} (env : Vector Lft scope)
      (metadata : TypeRequirements) (self : PackedType GF) :
      ScopedArguments scope arity → Vector (PackedType GF) arity
    | .nil => #v[]
    | .push args ty => (args.interp env metadata self).push (ty.interp env metadata self)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
