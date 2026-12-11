module

public import Silmaril.Logic.Lem.Recursion.Nominal.Thms

/-! # Folds of polymorphic binary trees with a parameter at each leaf -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core

structure Tree where
  path : List String
  name : String
  leaf : String
  node : String
  old : List TypeCtor
  deriving DecidableEq

namespace Tree
variable (a : Tree)

abbrev header : Datatype.Header := ⟨a.path, [a.name], 1, 0, a.old⟩
abbrev root : Fin 1 := 0
abbrev tip : Fin 2 := 0
abbrev fork : Fin 2 := 1
abbrev group : Datatype.Group a.header :=
  ⟨fun _ => .variant [a.leaf, a.node] (Fin.cases
    ⟨1, fun _ => .atom ⟨.param 0, trivial⟩⟩ (fun _ => ⟨2, fun _ => .member root⟩))⟩

abbrev self : Ty 1 := a.header.self Fin.elim0 root
abbrev param : Ty 1 := .param 0
abbrev method (y : Ty 1) := param.arr y
abbrev join (y : Ty 1) := y.arr (y.arr y)
abbrev foldTy (y : Ty 1) := (method y).arr ((join y).arr (a.self.arr y))

variable {I : TypeModel} (h : a.group.Realizes I) (δ : TyEnv 1)

def ofLeaf (v : Val δ param) : Val δ a.self :=
  h.make Fin.elim0 δ root tip (fun _ => v)

def ofNode (l r : Val δ a.self) : Val δ a.self :=
  h.make Fin.elim0 δ root fork (Fin.cases l (fun _ => r))

variable (y : Ty 1)

def algebra (m : Val δ (method y)) (op : Val δ (join y)) :
    a.group.Algebra (a.header.values I Fin.elim0 δ) (fun _ => Val δ y) :=
  fun _ => Fin.cases (fun xs => m (xs (0 : Fin 1)))
    (fun _ xs => op (xs (0 : Fin 2)) (xs (1 : Fin 2)))

def run : Val δ (a.foldTy y) :=
  fun m op t => h.fold (R := fun _ => @Val 1 I δ y) Fin.elim0 δ (a.algebra δ y m op) root t

/-- The two ordered source clauses. Neither commutativity nor any
other algebraic law of the selected methods is required. -/
def Equations (m : Val δ (method y)) (op : Val δ (join y)) (f : Val δ (a.self.arr y)) : Prop :=
  (∀ v, f (a.ofLeaf h δ v) = m v) ∧ (∀ l r, f (a.ofNode h δ l r) = op (f l) (f r))

end Tree
end Silmaril.Logic.Lem.Recursion.Nominal.Binary
