module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Recursive.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample

abbrev Scope : List VarSort := [.lft, .type]

def lifetime : LftTerm Scope := .var .here
def outer : Var Scope .type := .there .here

def ambient : TraitContext Scope := [(.copy, outer), (.send, outer), (.sync, outer)]
def parameters : Types Scope 1 := .cons (.var outer) .nil

/-- The first field uses an independent outer parameter. The second
field guards self under a shared reference at an ambient lifetime. -/
def body : ParametricRecursiveBody (LftTerm Scope) 1 :=
  .product [.parameter 0, .shared lifetime .self]

theorem guarded : body.Guarded :=
  .product (.cons (.parameter 0) (.cons (.shared lifetime .self) .nil))

def recursive : Ty Scope := .recursiveOpen body guarded parameters

def embedded : RecursiveBody (LftTerm Scope) := .shared lifetime .self

theorem embeddedGuard : embedded.Guarded := .shared lifetime .self

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.RecursiveTraitExample
