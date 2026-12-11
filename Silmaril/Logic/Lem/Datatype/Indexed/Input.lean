module

public import Silmaril.Logic.Lem.Datatype.Model.Thms

/-! # Closed domains of recursive function fields -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core

/-- No type parameter or nominal head can occur in a domain of this form. -/
inductive Input
  | bool
  | prod (left right : Input)
  deriving DecidableEq

namespace Input
variable {n k : Nat}

def template : Input → Template n k
  | .bool => .bool
  | .prod a b => .prod a.template b.template

def read? : (t : Template n k) → Option {b : Input // b.template = t}
  | .bool => some ⟨.bool, rfl⟩
  | .prod a b => do
    let ⟨x, hx⟩ ← read? a
    let ⟨y, hy⟩ ← read? b
    return ⟨.prod x y, congrArg₂ Numeric.Ty.prod hx hy⟩
  | _ => none

def Index : Input → Type
  | .bool => Bool
  | .prod a b => a.Index × b.Index

def first : (b : Input) → b.Index
  | .bool => false
  | .prod a b => (a.first, b.first)

def enum : (b : Input) → List b.Index
  | .bool => [false, true]
  | .prod a b => a.enum.product b.enum

theorem mem_enum : (b : Input) → (x : b.Index) → x ∈ b.enum
  | .bool, false => by change false ∈ [false, true]; decide
  | .bool, true => by change true ∈ [false, true]; decide
  | .prod a b, (x, y) => List.mem_flatMap.mpr ⟨x, mem_enum a x, List.mem_map_of_mem (mem_enum b y)⟩

theorem nodup : (b : Input) → b.enum.Nodup
  | .bool => by change [false, true].Nodup; decide
  | .prod a b => (nodup a).product (nodup b)

/-- Positions are precisely the possible inputs at every assignment. -/
def equiv (D : TypeModel) (ν : Sizes k) (δ : TyEnv n) :
    (b : Input) → b.Index ≃ @Val n D δ (b.template.erase ν)
  | .bool => Equiv.refl Bool
  | .prod a b => (equiv D ν δ a).prodCongr (equiv D ν δ b)

end Input
end Silmaril.Logic.Lem.Datatype.Indexed
