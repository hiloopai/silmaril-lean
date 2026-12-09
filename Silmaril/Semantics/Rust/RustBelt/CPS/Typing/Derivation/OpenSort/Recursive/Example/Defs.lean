module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample

open Iris Lifetime Packed

abbrev Scope : List VarSort := [.lft, .type]
abbrev LifetimeScope : List VarSort := [.lft]

def lifetime : LftTerm Scope := .var .here

/-- The outer type can occur outside a pointer. The occurrence of self
is guarded by the unique pointer at the ambient lifetime. -/
def body : ParametricRecursiveBody (LftTerm Scope) 1 :=
  .product [.parameter 0, .unique lifetime .self]

theorem guarded : body.Guarded :=
  .product (.cons (.parameter 0) (.cons (.unique lifetime .self) .nil))

def parameters : Types Scope 1 := .cons (.var (.there .here)) .nil

def recursive : Ty Scope := .recursiveOpen body guarded parameters

def widerType : Ty LifetimeScope :=
  .product (.cons (.shared (.var .here) .boolean) (.cons .integer .nil))

def specializeOuter (ty : Ty LifetimeScope) : Substitution Scope LifetimeScope
  | _, .here => Atom.var .here
  | _, .there .here => ty
  | _, .there (.there i) => nomatch i

variable {GF : BundledGFunctors} [TypeG GF]

def lifetimeEnv (κ : Lft) : Env GF LifetimeScope := Env.empty.extend (s := .lft) κ

def environment (κ : Lft) (outer : TypeMeaning GF) : Env GF Scope :=
  (Env.empty.extend (s := .type) outer).extend (s := .lft) κ

noncomputable def booleanOuter : TypeMeaning GF := .withoutRequirements boolPacked

noncomputable def widerOuter (κ : Lft) : TypeMeaning GF := widerType.interp (lifetimeEnv κ)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveExample
