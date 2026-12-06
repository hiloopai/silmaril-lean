module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs

@[expose] public section

namespace Silmaril.Compile.Core.Verified.StrongSequence

open Silmaril.Cerberus Core Core.Dynamics MemoryTrace.IntSlot
open Bmc.GlobalScalarInit.TypedBranch
open Bmc.GlobalScalarInit (Body)

/-- Embed an occurrence under a child edge, preserving its polarity and form. -/
def embed (edge : Nat) (r : SourceRow) : SourceRow := (edge :: r.1, r.2)

def parentRows (left right : List SourceRow) : List SourceRow := left.map (embed 0) ++ right.map (embed 1)

/-- The selected operations are an order-preserving subsequence of the
checked source rows. Inactive rows still occupy positions in `static`.
The routed plan supplies the typed operations at those selected positions. -/
structure LocatedPlan (file : Program) (labels : Labels) (id addr : Int)
    (static active : List SourceRow) (ops : List Op) (s : State) (old : Int) (t : State) : Prop where
  ordered : active.Sublist static
  forms : active.map (fun r => r.2.2) = ops.map Bmc.WitnessSmt.RankedReplay.formOf
  runs : RoutedPlan file labels id addr s old ops t

/-- A genuine typed strong-sequence node and its erased children. Independent
scans at the child and parent paths must agree; no carrier rows are assigned
from a trace or its readout values. -/
structure Checked (source : Body) where
  ann : List Annot
  pat : Pattern Sym
  left : Body
  right : Body
  actual : source = .mk ann (.sseq pat left right)
  rawLeft : EE
  rawRight : EE
  leftErased : erase 128 left = some rawLeft
  rightErased : erase 128 right = some rawRight
  leftRows : List SourceRow
  rightRows : List SourceRow
  leftSites : sites 128 [] left = some leftRows
  rightSites : sites 128 [] right = some rightRows
  leftRawSites : sites 128 [] rawLeft = some leftRows
  rightRawSites : sites 128 [] rawRight = some rightRows
  sourceSites : sites 129 [] source = some (parentRows leftRows rightRows)
  rawSites : sites 129 [] (.mk ann (.sseq pat rawLeft rawRight)) = some (parentRows leftRows rightRows)
  unique : ((parentRows leftRows rightRows).map Prod.fst).Nodup

def leftRank (left right : List SourceRow) (i : Fin left.length) : Fin (parentRows left right).length :=
  ⟨i.val, by simp [parentRows]; omega⟩

def rightRank (left right : List SourceRow) (i : Fin right.length) : Fin (parentRows left right).length :=
  ⟨left.length + i.val, by simp [parentRows]⟩

def Checked.raw {source : Body} (q : Checked source) : EE := .mk q.ann (.sseq q.pat q.rawLeft q.rawRight)

def compareRows (a b : Option (List SourceRow)) : Decidable (a = b) := inferInstance

def check (source : Body) : Option (Checked source) :=
  match source with
  | .mk ann (.sseq pat l r) =>
    match hl : erase 128 l, hr : erase 128 r, hls : sites 128 [] l, hrs : sites 128 [] r with
    | some l', some r', some ls, some rs =>
      let sr := sites 129 [] (.mk ann (.sseq pat l r) : Body)
      let rr := sites 129 [] (.mk ann (.sseq pat l' r') : EE)
      let want := some (parentRows ls rs)
      letI : Decidable (sites 128 [] l' = some ls) := compareRows _ _
      letI : Decidable (sites 128 [] r' = some rs) := compareRows _ _
      letI : Decidable (sr = want) := compareRows _ _
      letI : Decidable (rr = want) := compareRows _ _
      if h : sites 128 [] l' = some ls ∧ sites 128 [] r' = some rs ∧
          sr = want ∧ rr = want ∧
          ((parentRows ls rs).map Prod.fst).Nodup then
        some ⟨ann,pat,l,r,rfl,l',r',hl,hr,ls,rs,hls,hrs,h.1,h.2.1,
          h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
      else none
    | _, _, _, _ => none
  | _ => none

end Silmaril.Compile.Core.Verified.StrongSequence
