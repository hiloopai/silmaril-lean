module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs
public import Mathlib.Logic.Function.Defs

/-! # Positions of the operands of an inductive relation group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage
open Elaboration Reconstruction

/-- A missing column denotes the complete premise. Every other
column denotes one written argument of the rule's conclusion. -/
abbrev Slot (rs : List Surface.Rule) :=
  (k : Fin rs.length) × Option (Fin (rs.get k).args.length)

variable {rs : List Surface.Rule}

def Slot.expr : Slot rs → Surface.Expr
  | ⟨k, none⟩ => (rs.get k).premise
  | ⟨k, some j⟩ => (rs.get k).args.get j

def Slot.row (k : Fin rs.length) : List (Slot rs) :=
  ⟨k, none⟩ :: List.ofFn fun j => ⟨k, some j⟩

def slots (rs : List Surface.Rule) : List (Slot rs) :=
  (List.finRange rs.length).flatMap Slot.row

/-- The frame carries the actual globals. An adapter can report a
different previous world with the same frame. -/
abbrev LocatedTree (w : Frame) (ns : Namespace) (e : Surface.Expr) :=
  (c : Whole.Context) × Expression.Tree w.lookup ns c.params c.forms c.locals c.ctx e.val c.type

abbrev ClauseTrees (w : Frame) (ns : Namespace) (rs : List Surface.Rule) :=
  (x : Slot rs) → LocatedTree w ns x.expr

end Silmaril.Logic.Lem.Indreln.Source.Coverage
