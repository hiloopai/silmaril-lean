module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {Γ : List VarSort} {n : Nat}

mutual
  /-- Express embedded data using the ordinary trait grammar under one self binder. -/
  def openDataBody : RecursiveBody (LftTerm Γ) → Ty (.type :: Γ)
    | .self => .var .here
    | .unit => .product .nil
    | .boolean => .boolean
    | .integer => .integer
    | .owned allocation body => .owned allocation (openDataBody body)
    | .unique κ body => .unique (κ.rename fun i => .there i) (openDataBody body)
    | .shared κ body => .shared (κ.rename fun i => .there i) (openDataBody body)
    | .product fields => .product (openDataFields fields)
    | .sum variants => .sum (openDataFields variants)

  def openDataFields (fields : List (RecursiveBody (LftTerm Γ))) : Types (.type :: Γ) fields.length :=
    match fields with
    | [] => .nil
    | head :: rest => .cons (openDataBody head) (openDataFields rest)
end

mutual
  /-- Use the nearest type slot only for self. Each outer parameter is
  weakened from the surrounding scope, as are lifetime atoms. -/
  def openRecursiveBody (parameters : Types Γ n) : ParametricRecursiveBody (LftTerm Γ) n → Ty (.type :: Γ)
    | .data body => openDataBody body
    | .parameter slot => (parameters.get slot).rename fun i => .there i
    | .owned allocation body => .owned allocation (openRecursiveBody parameters body)
    | .unique κ body => .unique (κ.rename fun i => .there i) (openRecursiveBody parameters body)
    | .shared κ body => .shared (κ.rename fun i => .there i) (openRecursiveBody parameters body)
    | .product fields => .product (openRecursiveFields parameters fields)
    | .sum variants => .sum (openRecursiveFields parameters variants)

  def openRecursiveFields (parameters : Types Γ n) (fields : List (ParametricRecursiveBody (LftTerm Γ) n)) :
      Types (.type :: Γ) fields.length :=
    match fields with
    | [] => .nil
    | head :: rest => .cons (openRecursiveBody parameters head) (openRecursiveFields parameters rest)
end


end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
