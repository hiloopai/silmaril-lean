module

public import Silmaril.SSA.ControlFlow.Defs
public import Silmaril.Semantics.Region.Certified.Defs

/-! A parser relates an existing graph row to a proposed region tree.
Graph validity, tree shape and execution have separate certificates. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region
open Silmaril.Semantics.Region.Tree
open Silmaril.Semantics.Graph

/-- Reuse the graph's existing observer. A raw row may be displayed or
compared independently of the backend's admission rule. -/
class RegionParser (G : Type*) (L : outParam Type*) where
  view : CFGLike G L
  valid : G → Prop

instance {L} : RegionParser (FlatCFG L) L := ⟨Certified.cfgView, FlatCFG.SourceClosed⟩

namespace RegionParser
variable {G L V Seg : Type*} [RegionParser G L]

def flat (g : G) : FlatCFG L :=
  ⟨view.entry g, view.internal g, view.exits g, fun a => {b | (view.graph g).edge a b}⟩

/-- Reconstruct all outgoing adjacency independently of the parent links. -/
def parse (g : G) (r : TreeRow V Seg L) : SegCFG V Seg L := SegCFG.lift r (flat g)

/-- Require a unique source for each live label and no invisible edges.
Inactive vertices are allowed, as in the dominator proposal on Nat. -/
def Faithful (t : SegCFG V Seg L) : Prop :=
  UniqueLabels t.region.body ∧ ∀ v, t.region.body.labelAt v = none → t.successors v = ∅

/-- Lossless structural parsing. Rootedness or dominance, if desired,
is certified separately on the proposed parent relation. -/
def Parses (g : G) (t : SegCFG V Seg L) : Prop :=
  valid g ∧ Faithful t ∧ t.flatten = flat g

/-- Coverage of *actual* steps on the invariant domain. This is
independent of any tree and may overapproximate feasible edges. -/
def Tracks {S E H} (g : G) (T : TransitionSystem S L E H) (I : S → Prop) : Prop :=
  ∀ s es t, I s → T.pc s ∈ (flat g).internal → T.step s es t →
    T.pc t ∈ (flat g).successors (T.pc s) ∧ (T.pc t ∈ (flat g).internal → I t)

def ClosedExits (g : G) : Prop :=
  ∀ a b, b ∈ (flat g).successors a → b ∉ (flat g).internal → b ∈ (flat g).exits

end RegionParser
end Silmaril.SSA.ControlFlow
