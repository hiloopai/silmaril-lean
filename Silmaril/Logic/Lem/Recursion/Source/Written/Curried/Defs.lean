module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Whole
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # The written body of a single recursive function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Reconstruction
open Elaboration (World Scope)

variable {w : World} {s : Scope} {b : Source.Binding}
variable {span : Surface.Span} {ts : Surface.Targets}

def singleton (b : Source.Binding) (c : Whole.Context) : Whole.Plan (decl span ts [b]) :=
  fun _ => Whole.Family.single c

def singletonTrees {c : Whole.Context} (z : c.Tree w s.visible b.body.val) :
    (singleton (span := span) (ts := ts) b c).Trees w s := fun i _ =>
  (show (Whole.operands (decl span ts [b]).val).get i = b.body from List.mem_singleton.mp (List.get_mem _ i)).symm ▸ z

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
