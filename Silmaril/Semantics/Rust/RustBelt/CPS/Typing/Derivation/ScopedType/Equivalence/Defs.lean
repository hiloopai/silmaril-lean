module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Equivalence.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Iris Lifetime OwnedDerivation

mutual
  /-- Open equivalence at a common scoped lifetime environment. Callable
  binders have the same arity and appended lifetime positions. -/
  inductive Equiv (L : LocalCtx) (E : ExternalCtx) (metadata : TypeRequirements) :
      {scope : Nat} → Vector Lft scope → ScopedType scope → ScopedType scope → Prop where
    | data {scope : Nat} {env : Vector Lft scope} {a b : RecursiveBody (LifetimeRef scope)} :
        RecursiveBody.Equiv L E (a.mapLifetime (LifetimeRef.resolve env))
          (b.mapLifetime (LifetimeRef.resolve env)) → Equiv L E metadata env (.data a) (.data b)
    | function {scope binders arity : Nat} {env : Vector Lft scope}
        {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
        {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))} :
        (∀ (selected : Vector Lft binders) (call : Lft),
          scopedFunctionExternal (env ++ selected) metadata args₁ result₁ edges₁ call =
            scopedFunctionExternal (env ++ selected) metadata args₂ result₂ edges₂ call) →
        (∀ selected : Vector Lft binders, ArgumentsEquiv L E metadata (env ++ selected) args₂ args₁) →
        (∀ selected : Vector Lft binders, Equiv L E metadata (env ++ selected) result₁ result₂) →
        Equiv L E metadata env (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)

  /-- Match boxed argument types in order after interpreting their binders. -/
  inductive ArgumentsEquiv (L : LocalCtx) (E : ExternalCtx) (metadata : TypeRequirements) :
      {scope arity : Nat} → Vector Lft scope → ScopedArguments scope arity → ScopedArguments scope arity → Prop where
    | nil {scope : Nat} {env : Vector Lft scope} :
        ArgumentsEquiv L E metadata env .nil .nil
    | push {scope arity : Nat} {env : Vector Lft scope} {a b : ScopedType scope}
        {args₁ args₂ : ScopedArguments scope arity} :
        ArgumentsEquiv L E metadata env args₁ args₂ → Equiv L E metadata env a b →
        ArgumentsEquiv L E metadata env (.push args₁ a) (.push args₂ b)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
