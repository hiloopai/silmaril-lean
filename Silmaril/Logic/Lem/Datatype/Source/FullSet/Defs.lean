module

public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Recognize a field that would require an injection of a full powerset

Inspect the expanded Core type and the exact recursive instance.
A lexical name such as `set` or `tree` is insufficient.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.FullSet
open Core

def label? {n : Nat} (self field : Ty n) :
    Option {a : Ty n // field = Sugar.Sets.ty (.prod a self)} := do
  let .named c _ args := field | none
  if h : c.arity = 1 then
    let .prod a _ := args ⟨0, by omega⟩ | none
    if eq : field = Sugar.Sets.ty (.prod a self) then return ⟨a, eq⟩
    else none
  else none

def unsupported := "unsupported recursive occurrence or undeclared external operator"

def obstruction := "the full-set interpretation of set (label * self) admits no injective constructor for nonempty labels"

def diagnostic {n : Nat} (self field : Ty n) : String :=
  if (label? self field).isSome then obstruction else unsupported

end Silmaril.Logic.Lem.Datatype.Source.FullSet
