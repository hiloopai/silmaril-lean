module

public import Silmaril.Logic.Lem.Recursion.Nominal.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Defs

/-! # Predicate trees with labeled branches and an arbitrary input type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core

/-- Read the external types from the allocated family. In Cmm the
predicate domain contains several nominal types and expanded aliases. -/
structure Tree where
  path : List String
  name : String
  leaf : String
  node : String
  old : List TypeCtor
  domain : Datatype.Template 0 0
  label : Datatype.Template 0 0
  validDomain : domain.Uses old
  validLabel : label.Uses old

namespace Tree
variable (a : Tree)

abbrev header : Datatype.Header := ⟨a.path, [a.name], 0, 0, a.old⟩
abbrev root : Fin 1 := 0
abbrev tip : Fin 2 := 0
abbrev fork : Fin 2 := 1

abbrev predicate : a.header.Atom := ⟨.arr a.domain .bool, a.validDomain, trivial⟩
abbrev token : a.header.Atom := ⟨a.label, a.validLabel⟩

abbrev group : Datatype.Group a.header :=
  ⟨fun _ => .variant [a.leaf, a.node] (Fin.cases
    ⟨1, fun _ => .atom a.predicate⟩
    (fun _ => ⟨1, fun _ => .list (.prod (.atom a.token) (.member root))⟩))⟩

abbrev self := a.header.self Fin.elim0 root
abbrev arg := a.domain.erase Fin.elim0
abbrev edge := (a.label.erase Fin.elim0).prod a.self
abbrev result := a.arg.arr .bool
abbrev type := a.self.arr a.result
abbrev scheme : Scheme := ⟨0, a.type⟩

variable {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 0)

def ofLeaf (p : Val δ a.result) : Val δ a.self :=
  h.make Fin.elim0 δ root tip (fun _ => p)

def ofNode (xs : List (Val δ a.edge)) : Val δ a.self :=
  h.make Fin.elim0 δ root fork (fun _ => xs)

/-- Branches contain predicates already computed for the children.
The external input is supplied only when a predicate is applied. -/
def algebra : a.group.Algebra (a.header.values I Fin.elim0 δ) (fun _ => Val δ a.result) :=
  fun _ => Fin.cases (fun xs => xs (0 : Fin 1))
    (fun _ xs x => List.all (xs (0 : Fin 1)) (fun y => y.2 x))

def run : Val δ a.type :=
  fun t => h.fold (R := fun _ => @Val 0 I δ a.result) Fin.elim0 δ (a.algebra δ) root t

/-- Both source equations, stated with the traversal from the preceding
world applied to the original list of pairs. -/
def Equations (all : Val δ (All.ty a.edge)) (f : Val δ a.type) : Prop :=
  (∀ p x, f (a.ofLeaf h δ p) x = p x) ∧
  (∀ xs x, f (a.ofNode h δ xs) x = all (fun y => f y.2 x) xs)

end Tree
end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
