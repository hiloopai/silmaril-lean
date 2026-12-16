module

public import Silmaril.SSA.ControlFlow.Regions.Defs
public import Silmaril.Semantics.Region.Tree.CFG.Thms
public import Silmaril.Semantics.Region.Semantic.Thms
import Silmaril.Proofs.SSA.ControlFlow.Regions

public section
namespace Silmaril.SSA.ControlFlow.RegionParser
open Silmaril.SSA.ControlFlow
open Silmaril.SSA.ControlFlow.RegionParser
open Silmaril.Semantics.Region
open Silmaril.Semantics.Region.Tree

variable {G L V Seg S E H : Type*} [RegionParser G L]

/-- The reverse of flatten-lift requires unique labels and empty adjacency
at unlabelled nodes. Parent links and support annotations survive unchanged. -/
theorem lift_flatten (t : SegCFG V Seg L) (ok : Faithful t) :
    SegCFG.lift t.region t.flatten = t :=
  Proofs.SSA.ControlFlow.Regions.lift_flatten t ok

/-- Complete criterion for a particular proposed decomposition. -/
theorem parses_iff (g : G) (t : SegCFG V Seg L) :
    Parses g t ↔ valid g ∧ UniqueLabels t.region.body ∧
      LabelCover t.region (flat g) ∧ parse g t.region = t :=
  Proofs.SSA.ControlFlow.Regions.parses_iff g t

/-- Parsing an overapproximation retains the unique live source and
every actual successor there. Feasibility of other edges is independent. -/
theorem parsed_step {g : G} {t : SegCFG V Seg L} (parsed : Parses g t)
    {T : TransitionSystem S L E H} {I} (tracks : Tracks g T I) {s es u}
    (hs : I s) (inside : T.pc s ∈ (flat g).internal) (step : T.step s es u) :
    ∃! v, t.region.body.labelAt v = some (T.pc s) ∧ T.pc u ∈ t.successors v :=
  Proofs.SSA.ControlFlow.Regions.parsed_step parsed tracks hs inside step

theorem first_exit_sound {g : G} {T : TransitionSystem S L E H} {I}
    (tracks : Tracks g T I) (closed : ClosedExits g) :
    Sound T I (· ∈ (flat g).internal) (· ∈ (flat g).exits) :=
  Proofs.SSA.ControlFlow.Regions.first_exit_sound tracks closed

end Silmaril.SSA.ControlFlow.RegionParser
