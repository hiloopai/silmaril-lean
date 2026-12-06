module

public import Silmaril.Compiler.Core.Verified.StrongSequence.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Defs

@[expose] public section

namespace Silmaril.Compile.Core.Verified.StrongSequence.Ranked

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit.TypedBranch WitnessSmt RankedReplay
open Core.MemoryTrace.IntSlot

/-- An operation supplied by a source checker at a particular checked site.
Form equality alone does not furnish a source or execution link. -/
structure Row where
  site : SourceRow
  op : Op
  active : Bool
  form : site.2.2 = formOf op

def Row.under (edge : Nat) (r : Row) : Row := ⟨embed edge r.site,r.op,r.active,r.form⟩

def join (left right : List Row) : List Row := left.map (Row.under 0) ++ right.map (Row.under 1)

def leftIndex (left right : List Row) (i : Fin left.length) : Fin (join left right).length :=
  ⟨i.val, by simp [join]; omega⟩

def rightIndex (left right : List Row) (i : Fin right.length) : Fin (join left right).length :=
  ⟨left.length + i.val, by simp [join]⟩

def carrier (rows : List Row) (initial : Int) (fits : Mem.Concrete.IntRange initial) : Carrier rows.length :=
  ⟨initial,fits,fun i => (rows.get i).op⟩

def activity (rows : List Row) : Rank rows.length → Bool := Fin.cases true (fun i => (rows.get i).active)

/-- Local single-thread/single-slot construction, not a projection of an
upstream CAT environment or RF/clock model. -/
def fixed (rows : List Row) (initial : Int) (fits : Mem.Concrete.IntRange initial) (tid : Nat) :
    Fixed (rows.length + 1) := synthesize (carrier rows initial fits) (activity rows) tid

end Silmaril.Compile.Core.Verified.StrongSequence.Ranked
