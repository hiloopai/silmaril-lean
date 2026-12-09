module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample

abbrev Scope : List VarSort := [.val, .lft, .lft, .type]

def address : Val Scope := .var .here
def outer : LftTerm Scope := .var (.there .here)
def loan : LftTerm Scope := .var (.there (.there .here))
def parameter : Var Scope .type := .there (.there (.there .here))

def pointee (ty : Ty Scope) : Ty Scope :=
  .product (.cons (.box (.unique loan ty)) (.cons (.owned 3 (.unique outer ty)) .nil))

def view (ty : Ty Scope) : Ty Scope := .shared outer (pointee ty)

def captures (ty : Ty Scope) : Resources Scope := [.hasty (.root address) (view ty)]

def sendOnly : TraitContext Scope := [(.send, parameter)]
def syncOnly : TraitContext Scope := [(.sync, parameter)]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.PointerTraitExample
