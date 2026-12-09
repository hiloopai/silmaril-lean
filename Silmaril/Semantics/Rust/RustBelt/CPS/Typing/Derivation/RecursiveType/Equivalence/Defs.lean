module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.LifetimeInclusion.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open OwnedDerivation

mutual
  /-- Open equivalence assumes equivalence of the two substitutions for
  `self`. Lifetime changes require syntactic inclusions in both directions. -/
  inductive Equiv (L : LocalCtx) (E : ExternalCtx) : RecursiveBody → RecursiveBody → Prop where
    | self : Equiv L E .self .self
    | unit : Equiv L E .unit .unit
    | integer : Equiv L E .integer .integer
    | boolean : Equiv L E .boolean .boolean
    | owned (n : Nat) {a b} : Equiv L E a b → Equiv L E (.owned n a) (.owned n b)
    | shared {κ κ' a b} : LifetimeInclusion L E κ κ' → LifetimeInclusion L E κ' κ →
        Equiv L E a b → Equiv L E (.shared κ a) (.shared κ' b)
    | unique {κ κ' a b} : LifetimeInclusion L E κ κ' → LifetimeInclusion L E κ' κ →
        Equiv L E a b → Equiv L E (.unique κ a) (.unique κ' b)
    | product {as₁ as₂} : Equivs L E as₁ as₂ → Equiv L E (.product as₁) (.product as₂)
    | sum {as₁ as₂} : Equivs L E as₁ as₂ → Equiv L E (.sum as₁) (.sum as₂)
    | unitProduct {a b} : Equiv L E a b → Equiv L E (.product [.unit, a]) b
    | symm {a b} : Equiv L E a b → Equiv L E b a

  /-- Product fields and sum variants are compared in order. -/
  inductive Equivs (L : LocalCtx) (E : ExternalCtx) :
      List RecursiveBody → List RecursiveBody → Prop where
    | nil : Equivs L E [] []
    | cons {a b as₁ as₂} : Equiv L E a b → Equivs L E as₁ as₂ → Equivs L E (a :: as₁) (b :: as₂)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
