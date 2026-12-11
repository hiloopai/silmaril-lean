module

public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Defs
import Mathlib.Data.Fin.SuccPred
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Coverage.Slots

/-! # Ordered clause trees as a whole-declaration plan -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Coverage
open Elaboration Reconstruction

variable {ts : Surface.Targets} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {d : Surface.Decl} (src : d.val = .relations ts ms rs)
include src

theorem slots_eq : (slots rs).map Slot.expr = Whole.operands d.val := by
  rw [src]; exact Proofs.operands rs ts ms

theorem slots_length : (Whole.operands d.val).length = (slots rs).length := by
  rw [← slots_eq src, List.length_map]

def locate (i : Fin (Whole.operands d.val).length) : Slot rs :=
  (slots rs).get (i.cast (slots_length src))

/-- This remains a bijection when two rules or operands have identical syntax. -/
theorem locate_bijective : Function.Bijective (locate src) :=
  (Proofs.positions rs).comp (finCongr (slots_length src)).bijective

theorem locate_expr (i : Fin (Whole.operands d.val).length) :
    (locate src i).expr = (Whole.operands d.val).get i := by
  have h := congrArg (fun es : List Surface.Expr => es[i.val]?) (slots_eq src)
  simpa [locate, show i.val < (slots rs).length from (i.cast (slots_length src)).isLt] using h

variable {w : World} {s : Scope} (cs : ClauseTrees w.frame s.visible rs)

def ClauseTrees.plan : Whole.Plan d :=
  fun i => .single (cs (locate src i)).1

def ClauseTrees.trees : (cs.plan src).Trees w s :=
  fun i _ => (locate_expr src i) ▸ (cs (locate src i)).2

theorem ClauseTrees.operand (i) (ν : (cs.plan src i).Index) :
    HEq (cs.trees src i ν) (cs (locate src i)).2 := by
  exact eqRec_heq (φ := fun e : Surface.Expr => (cs (locate src i)).1.Tree w s.visible e.val)
    (locate_expr src i) (cs (locate src i)).2

end Silmaril.Logic.Lem.Indreln.Source.Coverage
