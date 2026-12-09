module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Substitution.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime OwnedDerivation

/-- Keep the enclosing positions and replace the source's newly bound positions.
Each replacement may name any target position or a fixed lifetime. -/
def LifetimeSubstitution.selectBinders (scope targetBinders : Nat) {sourceBinders : Nat}
    (selection : LifetimeSubstitution sourceBinders (scope + targetBinders)) :
    LifetimeSubstitution (scope + sourceBinders) (scope + targetBinders) :=
  Fin.addCases (fun i => .bound (i.castAdd targetBinders)) selection

namespace ScopedType

open RecursiveBody (Polarity)

mutual
  /-- Open structural inclusion at a common lifetime environment and
  recursive metadata. Each callable compares contracts at the target environment. The source
  binder can use that choice directly or be reindexed before comparison. -/
  inductive Subtype (L : LocalCtx) (metadata : TypeRequirements) :
      {scope : Nat} → Vector Lft scope → ExternalCtx → Polarity → ScopedType scope → ScopedType scope → Prop where
    | data {scope : Nat} {env : Vector Lft scope} {E p} {a b : RecursiveBody (LifetimeRef scope)} :
        RecursiveBody.Subtype L E p (a.mapLifetime (LifetimeRef.resolve env))
          (b.mapLifetime (LifetimeRef.resolve env)) → Subtype L metadata env E p (.data a) (.data b)
    | function {scope binders arity : Nat} {env : Vector Lft scope} {E p}
        {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
        {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))} :
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          CallOutlives L EE (scopedFunctionExternal extended metadata args₁ result₁ edges₁ call)) →
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          ArgumentsSubtype L metadata extended EE p.flip args₂ args₁) →
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          Subtype L metadata extended EE p result₁ result₂) →
        Subtype L metadata env E p (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)

    | specialize {scope sourceBinders targetBinders arity : Nat} {env : Vector Lft scope} {E p}
        {args₁ : ScopedArguments (scope + sourceBinders) arity} {result₁ : ScopedType (scope + sourceBinders)}
        {edges₁ : List (LifetimeRef (scope + sourceBinders) × LifetimeRef (scope + sourceBinders))}
        {args₂ : ScopedArguments (scope + targetBinders) arity} {result₂ : ScopedType (scope + targetBinders)}
        {edges₂ : List (LifetimeRef (scope + targetBinders) × LifetimeRef (scope + targetBinders))}
        (selection : LifetimeSubstitution sourceBinders (scope + targetBinders)) :
        (∀ (selected : Vector Lft targetBinders) (call : Lft),
          let extended := env ++ selected
          let σ := selection.selectBinders scope targetBinders
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          CallOutlives L EE (scopedFunctionExternal extended metadata
            (args₁.subst σ) (result₁.subst σ) (σ.edges edges₁) call)) →
        (∀ (selected : Vector Lft targetBinders) (call : Lft),
          let extended := env ++ selected
          let σ := selection.selectBinders scope targetBinders
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          ArgumentsSubtype L metadata extended EE p.flip args₂ (args₁.subst σ)) →
        (∀ (selected : Vector Lft targetBinders) (call : Lft),
          let extended := env ++ selected
          let σ := selection.selectBinders scope targetBinders
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          Subtype L metadata extended EE p (result₁.subst σ) result₂) →
        Subtype L metadata env E p
          (.function sourceBinders args₁ result₁ edges₁) (.function targetBinders args₂ result₂ edges₂)

  /-- Pointwise inclusion of ordered, equally sized argument vectors. -/
  inductive ArgumentsSubtype (L : LocalCtx) (metadata : TypeRequirements) :
      {scope : Nat} → {arity : Nat} → Vector Lft scope → ExternalCtx → Polarity →
      ScopedArguments scope arity → ScopedArguments scope arity → Prop where
    | nil {scope : Nat} {env : Vector Lft scope} {E p} :
        ArgumentsSubtype L metadata env E p .nil .nil
    | push {scope arity : Nat} {env : Vector Lft scope} {E p} {a b : ScopedType scope}
        {args₁ args₂ : ScopedArguments scope arity} :
        ArgumentsSubtype L metadata env E p args₁ args₂ → Subtype L metadata env E p a b →
        ArgumentsSubtype L metadata env E p (.push args₁ a) (.push args₂ b)
end

end ScopedType

/-- The callable head before its captured lifetime environment is interpreted. -/
def RecursiveCallable.scopedType {arity : Nat} (signature : RecursiveCallable arity) : ScopedType signature.scope :=
  .function signature.binders signature.inputs signature.result signature.declared

/-- Use the source's captured lifetimes in the target scope. Its local binders
are lifted by `ScopedType.subst`, so these fixed positions cannot capture them. -/
def RecursiveCallable.inScope {arity : Nat} (signature : RecursiveCallable arity) (scope : Nat) : ScopedType scope :=
  signature.scopedType.subst (fun i => .fixed (signature.ambient.get i))

/-- A positive open witness between the guarded heads in the target scope.
Both signatures keep their own captured lifetimes and common CPS arity. -/
def RecursiveCallable.Specializes {arity : Nat} (L : LocalCtx) (E : ExternalCtx)
    (source target : RecursiveCallable arity) : Prop :=
  ScopedType.Subtype L ⟨[], []⟩ target.ambient E .positive (source.inScope target.scope) target.scopedType

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
