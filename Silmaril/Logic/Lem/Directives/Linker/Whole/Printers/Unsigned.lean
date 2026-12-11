module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Template

/-! # Word shifts with the operator written between its operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration

/-- The pinned parser returns three applications headed by an empty
quotation. Preserve every child and the parentheses around the count. -/
structure Unsigned where
  text : String
  x : Surface.Name
  y : Surface.Name
  left : Surface.Span
  first : Surface.Span
  empty : Surface.Span
  arg : Surface.Span
  op : Surface.Span
  paren : Surface.Span
  count : Surface.Span
  unat : Surface.Span
  amount : Surface.Span

namespace Unsigned

abbrev word : Ty 0 := Library.Numbers.FixedTypes.int32
abbrev shift := word.arr (.arr .nat word)
abbrev infixHead := word.arr (shift.arr (.arr .nat word))
abbrev symbol (o : Library.Word.Shift) := Library.Word.Symbol.compat32 (.shift o)

def rhs (u : Unsigned) : Surface.ExprNode :=
  let x := Surface.ExprNode.app ⟨u.empty, .backend ""⟩ ⟨u.arg, .ident ⟨u.x, []⟩⟩
  let y := Surface.ExprNode.app ⟨u.unat, .backend "unat"⟩ ⟨u.amount, .ident ⟨u.y, []⟩⟩
  .app ⟨u.left, .app ⟨u.first, x⟩ ⟨u.op, .backend u.text⟩⟩ ⟨u.paren, .paren ⟨u.count, y⟩⟩

def read : (e : Surface.ExprNode) → Option {u : Unsigned // u.rhs = e}
  | .app ⟨l, .app ⟨f, .app ⟨a, .backend ""⟩ ⟨b, .ident ⟨x, []⟩⟩⟩ ⟨op, .backend text⟩⟩
      ⟨par, .paren ⟨c, .app ⟨d, .backend "unat"⟩ ⟨e, .ident ⟨y, []⟩⟩⟩⟩ =>
    some ⟨⟨text, x, y, l, f, a, b, op, par, c, d, e⟩, rfl⟩
  | _ => none

abbrev Slots (u : Unsigned) (x y : String) : Prop :=
  [x,y].finIdxOf? u.x.val = some 0 ∧ [x,y].finIdxOf? u.y.val = some 1

def needs (u : Unsigned) : Needs 0 := [("", infixHead), (u.text, shift), ("unat", word.arr .nat)]

def body {t} (u : Unsigned) (p : Standard.Prepared t) (w : World) (ns : Namespace)
    {x y : String} (slots : u.Slots x y) :
    Template p w ns [] [x,y] (fun _ => word) u.rhs word :=
  ⟨u.needs, .app (.app
    (.app (.form (.token (.head _)) fun i => i.elim0) (.var rfl slots.1))
    (.form (.token (.tail _ (.head _))) fun i => i.elim0))
    (.paren (.app (.form (.token (.tail _ (.tail _ (.head _)))) fun i => i.elim0) (.var rfl slots.2)))⟩

abbrev Value (D : TypeModel) := @Val _ D (environment D Fin.elim0) word

/-- Read the argument in the fixed-width carrier of the realized symbol. -/
def bits {D E : TypeModel} {P : Library.Word.Profile} (hd : D = P.types E) : Value D ≃ BitVec 32 :=
  Equiv.cast (congrArg Value hd)

variable {D : TypeModel} (bits : Value D ≃ BitVec 32) (o : Library.Word.Shift)

def operation : Value D → Nat → Value D := fun x n => bits.symm (o.run (bits x) n)
def countOf : Value D → Nat := fun y => (bits y).toNat

/-- The empty quotation prints nothing. Its interpretation at this
higher-order type puts the printed operator between the two operands. -/
structure Equations (K : Operations D) (text : String) : Prop where
  empty : lookup K .isabelle Fin.elim0 "" infixHead = some (fun x f => f x)
  op : lookup K .isabelle Fin.elim0 text shift = some (operation bits o)
  count : lookup K .isabelle Fin.elim0 "unat" (word.arr .nat) = some (countOf bits)

/-- One partial interpretation for the three operators. It supplies
nothing at another backend or ground type. -/
def ground (ty a : Ty 0) (x : @Val _ D (environment D Fin.elim0) ty) : Option (@Val _ D Fin.elim0 a) :=
  letI := D
  if h : ty.subst Fin.elim0 = a then
    some (h ▸ cast (congrArg HOL.Pointed.carrier (ty.denote_subst Fin.elim0 Fin.elim0)).symm x)
  else none

def table : Operations D := fun t text a =>
  match t, text with
  | .isabelle, "" => ground infixHead a (fun x f => f x)
  | .isabelle, "unat" => ground (word.arr .nat) a (countOf bits)
  | .isabelle, "<<" => ground shift a (operation bits .left)
  | .isabelle, ">>" => ground shift a (operation bits .right)
  | .isabelle, ">>>" => ground shift a (operation bits .arithmetic)
  | _, _ => none

end Unsigned
end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
