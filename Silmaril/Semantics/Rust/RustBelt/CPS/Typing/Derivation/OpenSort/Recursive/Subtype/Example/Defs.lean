module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveSubtypeExample

open Iris Lifetime

abbrev Scope : List VarSort := [.lft, .lft, .type]

def short : LftTerm Scope := .var .here
def long : LftTerm Scope := .var (.there .here)
def outer : Ty Scope := .var (.there (.there .here))

def external : Edges Scope := [(short, long)]
def locals : LocalLifetimes Scope := [(short, [])]

def parameters : Types Scope 1 := .cons outer .nil

/-- Each body places the arbitrary outer type beside a shared pointer to
its own self. The source pointer has the longer lifetime. -/
def body (κ : LftTerm Scope) : ParametricRecursiveBody (LftTerm Scope) 1 :=
  .product [.parameter 0, .shared κ .self]

theorem guarded (κ : LftTerm Scope) : (body κ).Guarded :=
  .product (.cons (.parameter 0) (.cons (.shared κ .self) .nil))

def recursive (κ : LftTerm Scope) : Ty Scope := .recursiveOpen (body κ) (guarded κ) parameters

def environment {GF : BundledGFunctors} [TypeG GF] (short long : Lft) (ty : TypeMeaning GF) : Env GF Scope :=
  (((Env.empty (GF := GF)).extend (s := .type) ty).extend (s := .lft) long).extend (s := .lft) short

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveSubtypeExample
