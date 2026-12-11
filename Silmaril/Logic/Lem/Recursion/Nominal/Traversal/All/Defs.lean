module

public import Silmaril.Logic.Lem.Library.Lists.Fold.Check

/-! # The polymorphic traversal used by Lem's nested recursive clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All
open Core Elaboration Library.Lists
open Inline.Check (Symbol)

abbrev ty {n} (a : Ty n) := (a.arr .bool).arr (a.list.arr .bool)
abbrev elem : Ty 1 := .param 0
def key : Elaboration.Key := ["List", "all"]
abbrev Conj (w : World) := Symbol w ["Bool", "&&"] (.arr .bool (.arr .bool .bool) : Ty 0)

/-- A law of a particular symbol in the preceding world at every type,
including products with nominal children. -/
abbrev Resolved (w : World) :=
  {x : Symbol w key (ty elem) // ∀ δ p xs, x.value δ p xs = List.all xs p}

variable {w : World}

def foldRef (f : Fold.Resolved w .left) : Ref w.frag 1 :=
  ⟨_, f.val.sym, Fin.cases .bool (fun _ => elem)⟩

def andRef (c : Conj w) : Ref w.frag 1 := ⟨_, c.sym, Fin.elim0⟩

abbrev locals := (((one (elem.arr .bool)).push elem.list).push .bool).push elem

/-- In the inner lambda the locals are element, accumulator, list and
predicate, in that order. The left fold keeps its actual symbol. -/
def viaFold (f : Fold.Resolved w .left) (step : Term w.frag locals .bool) :
    Term w.frag Fin.elim0 (ty elem) :=
  .lam (.lam (.app (.app (.app ((foldRef f).term (a := Fold.left.ty elem .bool) rfl)
    (.lam (.lam step))) (.bool true)) (.var 0)))

def body (f : Fold.Resolved w .left) (c : Conj w) : Term w.frag Fin.elim0 (ty elem) :=
  viaFold f (.app (.app ((andRef c).term (a := .arr .bool (.arr .bool .bool)) rfl)
    (.app (.var 3) (.var 0))) (.var 1))

/-- Both selected Bool printers expand conjunction to a conditional. -/
def inlined (f : Fold.Resolved w .left) : Term w.frag Fin.elim0 (ty elem) :=
  viaFold f (.app (.app (.app ((Data.cond .bool).map w.data)
    (.app (.var 3) (.var 0))) (.var 1)) (.bool false))

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All
