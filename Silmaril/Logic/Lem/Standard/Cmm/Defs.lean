module

public import Silmaril.Logic.Lem.Directives.Cmm.Linked
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Defs

/-! # Cmm's source order and the differently typed HOL4 printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives.Cmm

def key : Key := ["Cmm", "strict_total_order_over"]
abbrev sourceType := set.arr (rel.arr .bool)
abbrev nativeType := rel.arr (set.arr .bool)
abbrev eqDict := Library.Collections.eqType.dict elt
abbrev overType := Ty.bool.arr nativeType
abbrev totalType := Ty.bool.arr (eqDict.arr nativeType)
/-- The unsigned Cmm wrapper has Eq before SetType. The signed
Relation.isTotalOrderOn above keeps its declared SetType, Eq prefix. -/
abbrev orderType := eqDict.arr (Ty.bool.arr sourceType)
abbrev orderScheme : Scheme := ⟨1, orderType⟩

variable {α : Type} (s : α → Bool) (r : α × α → Bool)

def Over : Prop := ∀ x y, r (x,y) = true → s x = true ∧ s y = true

/-- Reflexivity, restricted transitivity, antisymmetry and totality,
in the order of the conjuncts in Relation.lem. -/
def TotalOn : Prop :=
  ((∀ x, s x = true → r (x,x) = true) ∧
   (∀ x, s x = true → ∀ y, s y = true → ∀ z, s z = true →
      r (x,y) = true → r (y,z) = true → r (x,z) = true) ∧
   (∀ x, s x = true → ∀ y, s y = true → r (x,y) = true → r (y,x) = true → x = y)) ∧
  ∀ x, s x = true → ∀ y, s y = true → r (x,y) = true ∨ r (y,x) = true

def SourceOrder : Prop := Over s r ∧ TotalOn s r

/-- set_relationTheory.strict_linear_order_def. The relation comes first.
Domain and range inclusion are written jointly. -/
def StrictLinear (r : α × α → Bool) (s : α → Bool) : Prop :=
  Over s r ∧
  (∀ x y z, r (x,y) = true → r (y,z) = true → r (x,z) = true) ∧
  (∀ x, r (x,x) ≠ true) ∧
  (∀ x y, s x = true → s y = true → x ≠ y → r (x,y) = true ∨ r (y,x) = true)

/-- HOL4's non-strict linear_order has global transitivity and antisymmetry. -/
def Linear (r : α × α → Bool) (s : α → Bool) : Prop :=
  Over s r ∧
  (∀ x y z, r (x,y) = true → r (y,z) = true → r (x,z) = true) ∧
  (∀ x y, r (x,y) = true → r (y,x) = true → x = y) ∧
  (∀ x y, s x = true → s y = true → r (x,y) = true ∨ r (y,x) = true)

open Classical in
noncomputable def offDiagonal : α × α → Bool := fun p => decide (p.1 ≠ p.2) && r p

variable {w : World}
open Library.Lists.Inline.Check (Symbol)

structure Names (w : World) where
  relOver : Symbol w ["Relation", "relOver"] overType
  relation : Symbol w ["Cmm", "relation_over"] (Ty.bool.arr sourceType)
  total : Symbol w ["Relation", "isTotalOrderOn"] totalType
  order : Symbol w key orderType

def Names.flip (x : Names w) : Term w.frag Fin.elim0 (Ty.bool.arr sourceType) :=
  .lam (.lam (.lam (lem_app% (Indreln.Binders.global x.relOver.sym) [.var 2, .var 0, .var 1])))

def Names.combine (x : Names w) (i : Inputs w.frame) : Body w.frag orderScheme :=
  letI := w.types
  .lam (.lam (.lam (.lam (lem_app% (i.lib.binary .conj) [
    lem_app% (Indreln.Binders.global x.relation.sym) [.var 2, .var 1, .var 0],
    lem_app% (Indreln.Binders.global x.total.sym) [.var 2, .var 3, .var 0, .var 1]]))))

end Silmaril.Logic.Lem.Standard.Cmm
