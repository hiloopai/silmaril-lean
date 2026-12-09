module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Lifetime

mutual
  /-- The appendix's Copy judgment on the supported recursive data grammar,
  under the assumption that the bound type variable is Copy. -/
  inductive Copyable : RecursiveBody → Prop where
    | self : Copyable .self
    | unit : Copyable .unit
    | integer : Copyable .integer
    | boolean : Copyable .boolean
    | shared (κ : Lft) (pointee : RecursiveBody) : Copyable (.shared κ pointee)
    | product {fields} : CopyableList fields → Copyable (.product fields)
    | sum {variants} : CopyableList variants → Copyable (.sum variants)

  inductive CopyableList : List RecursiveBody → Prop where
    | nil : CopyableList []
    | cons {ty types} : Copyable ty → CopyableList types → CopyableList (ty :: types)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
