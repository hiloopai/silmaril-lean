module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload

open Iris
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def concreteShort : Lifetime.Lft := ({Pos.xH} : Lifetime.Lft)

noncomputable def concreteLong : Lifetime.Lft := ({Pos.xO Pos.xH} : Lifetime.Lft)

def concreteValue : Value := .lit (.loc ⟨0, 0⟩)

/-- A closed witness for the frozen open scope. The ambient type is the
integer signature, while the two lifetime slots retain distinct values. -/
noncomputable def concreteEnv : Env GF Scope :=
  let e0 : Env GF [] := Env.empty
  let e1 := e0.extend (s := .lft) concreteLong
  let e2 := e1.extend (s := .lft) concreteShort
  let e3 := e2.extend (s := .val) concreteValue
  let e4 := e3.extend (s := .val) concreteValue
  let e5 := e4.extend (s := .val) concreteValue
  let e6 := e5.extend (s := .val) concreteValue
  e6.extend (s := .type) (TypeMeaning.withoutRequirements (GF := GF) intPacked)

/-- An explicit relation between an open payload environment and the concrete
owned interpretation used for extraction. The ambient type is retained as a
CoreType witness, and both source and target lifetime terms are retained as
concrete lifetime indices. -/
structure EnvRelation (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft)
    (short' long' : Lifetime.Lft) : Prop where
  ambient : (env.lookup (Var.here (s := .type))).ty = ambient.toCore.interp
  short : env.resolveLft short = short'
  long : env.resolveLft long = long'

def sourceCore (ambient : SignatureType Lifetime.Lft) (long' : Lifetime.Lft) : CoreType :=
  .product [ambient.toCore, .shared long' (.layout .integer)]

def targetCore (ambient : SignatureType Lifetime.Lft) (short' : Lifetime.Lft) : CoreType :=
  .product [ambient.toCore, .shared short' (.layout .integer)]

def payloadSignature (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) : FunctionSignature 1 :=
  ⟨#v[.core (.product [ambient, .shared long' (.layout .integer)])],
    .core (.product [ambient, .shared short' (.layout .integer)]), []⟩

def selectedPayloadScheme (ambient : SignatureType Lifetime.Lft) : FunctionScheme 1 :=
  .forLifetimes ⟨#v[.core (.product [ambient.mapLifetime LifetimeRef.fixed,
      .shared (.bound (0 : Fin 1)) (.layout .integer)])],
    .core (.product [ambient.mapLifetime LifetimeRef.fixed,
      .shared (.bound (0 : Fin 1)) (.layout .integer)]), []⟩

/-- Values occupying the four role-specific value positions of the frozen
layout scope. No distinctness or alias-freedom property is built into this
record. -/
structure RoleValues where
  callee : Value
  argument : Value
  receiver : Value
  unrelated : Value

def roleEnvironment (roles : RoleValues) : Environment :=
  [("moveBox", roles.callee), ("frame", roles.unrelated), ("arg", roles.argument)]

def ownedLinearSlot : Slot := .whole (Contents.ofCore (.owned 1 (.layout .integer)))

def ownedSourceSlot (ambient : SignatureType Lifetime.Lft) (long' : Lifetime.Lft) : Slot :=
  .whole (Contents.ofCore (sourceCore ambient long'))

def ownedTargetSlot (ambient : SignatureType Lifetime.Lft) (short' : Lifetime.Lft) : Slot :=
  .whole (Contents.ofCore (targetCore ambient short'))

def ownedPayloadContext (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) : Context :=
  [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
   (.var "frame", ownedLinearSlot), (.var "arg", ownedSourceSlot ambient long')]

def ownedResidualContext (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) : Context :=
  [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
   (.var "frame", ownedLinearSlot)]

/-- Explicit premises for the path-to-named bridge. The path equalities pin
the role values, while the ownership equalities identify the callable, the
one-cell owning integer frame, and the boxed source payload. -/
structure PathOwnedRelation (env : Env GF Scope) (roles : RoleValues)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) : Prop where
  relation : EnvRelation env ambient short' long'
  callee : calleePath.interp env = roles.callee.toExpr
  argument : argumentPath.interp env = roles.argument.toExpr
  unrelated : ((⟨.root unrelated, none⟩ : LayoutPath Scope).interp env) =
    roles.unrelated.toExpr
  callable : LayoutResource.interp env LayoutBoxSubtypeExample.callable =
    .hasty roles.callee.toExpr (Slot.function (.fixed (payloadSignature ambient short' long'))).own
  frame : LayoutResource.interp env LayoutBoxSubtypeExample.linear =
    ownedLinearSlot.entry roles.unrelated.toExpr
  source : LayoutResource.interp env (argumentPath.hasty (.box sourceType)) =
    (ownedSourceSlot ambient long').entry roles.argument.toExpr
  target : LayoutResource.interp env (argumentPath.hasty (.box targetType)) =
    (ownedTargetSlot ambient short').entry roles.argument.toExpr
  namedCallee : Environment.close (roleEnvironment roles) (.var "moveBox") = roles.callee.toExpr
  namedFrame : Environment.close (roleEnvironment roles) (.var "frame") = roles.unrelated.toExpr
  namedArgument : Environment.close (roleEnvironment roles) (.var "arg") = roles.argument.toExpr


end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
