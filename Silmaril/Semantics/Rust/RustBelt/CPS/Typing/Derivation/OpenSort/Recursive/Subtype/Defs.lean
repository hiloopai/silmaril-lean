module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open RecursiveBody (Polarity)

variable {Γ : List VarSort}

/-- Select a parameter expression before interpreting the surrounding environment. -/
def Types.get : {k : Nat} → Types Γ k → Fin k → Ty Γ
  | _, .nil, i => Fin.elim0 i
  | _, .cons head tail, i => Fin.cases head tail.get i

/-- Inclusion in the surrounding sorted lifetime context. The recursive
type binder adds no lifetime edges. -/
inductive LifetimeIncl (E : Edges Γ) (L : LocalLifetimes Γ) : LftTerm Γ → LftTerm Γ → Prop where
  | refl (κ) : LifetimeIncl E L κ κ
  | localParent {short long parents} :
      (short, parents) ∈ L → long ∈ parents → LifetimeIncl E L short long
  | externalEdge {short long} : (short, long) ∈ E → LifetimeIncl E L short long
  | trans {short mid long} : LifetimeIncl E L short mid → LifetimeIncl E L mid long → LifetimeIncl E L short long

mutual
  /-- Structural witnesses for the open premise of T-rec over parametric
  data. Outer parameters can be selected from different slots when their
  source expressions agree. Only positive self has an inclusion hypothesis. -/
  inductive RecursiveBodySubtype (E : Edges Γ) (L : LocalLifetimes Γ) :
      {n m : Nat} → Types Γ n → Types Γ m → Polarity →
      ParametricRecursiveBody (LftTerm Γ) n → ParametricRecursiveBody (LftTerm Γ) m → Prop where
    | self {n m : Nat} {left : Types Γ n} {right : Types Γ m} : RecursiveBodySubtype E L left right .positive .self .self
    | parameter {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p} (i : Fin n) (j : Fin m) :
        left.get i = right.get j → RecursiveBodySubtype E L left right p (.parameter i) (.parameter j)
    | unit {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p} :
        RecursiveBodySubtype E L left right p (.data .unit) (.data .unit)
    | integer {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p} :
        RecursiveBodySubtype E L left right p (.data .integer) (.data .integer)
    | boolean {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p} :
        RecursiveBodySubtype E L left right p (.data .boolean) (.data .boolean)
    | owned {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p a b} (allocation : Nat) :
        RecursiveBodySubtype E L left right p a b →
        RecursiveBodySubtype E L left right p (.owned allocation a) (.owned allocation b)
    | shared {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p a b κ κ'} :
        LifetimeIncl E L κ' κ → RecursiveBodySubtype E L left right p a b →
        RecursiveBodySubtype E L left right p (.shared κ a) (.shared κ' b)
    | unique {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p a b κ κ'} :
        LifetimeIncl E L κ' κ →
        RecursiveBodySubtype E L left right p a b → RecursiveBodySubtype E L right left p.flip b a →
        RecursiveBodySubtype E L left right p (.unique κ a) (.unique κ' b)
    | product {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p fields fields'} :
        RecursiveBodySubtypes E L left right p fields fields' →
        RecursiveBodySubtype E L left right p (.product fields) (.product fields')
    | sum {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p fields fields'} :
        RecursiveBodySubtypes E L left right p fields fields' →
        RecursiveBodySubtype E L left right p (.sum fields) (.sum fields')

  inductive RecursiveBodySubtypes (E : Edges Γ) (L : LocalLifetimes Γ) :
      {n m : Nat} → Types Γ n → Types Γ m → Polarity →
      List (ParametricRecursiveBody (LftTerm Γ) n) → List (ParametricRecursiveBody (LftTerm Γ) m) → Prop where
    | nil {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p} :
        RecursiveBodySubtypes E L left right p [] []
    | cons {n m : Nat} {left : Types Γ n} {right : Types Γ m} {p a b fields fields'} :
        RecursiveBodySubtype E L left right p a b →
        RecursiveBodySubtypes E L left right p fields fields' → RecursiveBodySubtypes E L left right p (a :: fields) (b :: fields')
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
