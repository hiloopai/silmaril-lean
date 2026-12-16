module

public import Silmaril.SSA.ControlFlow.Regions.Defs
public import Silmaril.Semantics.Region.Tree.CFG.Thms
public import Silmaril.Semantics.Region.Semantic.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Regions
open Silmaril.SSA.ControlFlow
open Silmaril.SSA.ControlFlow.RegionParser
open Silmaril.Semantics.Region
open Silmaril.Semantics.Region.Tree

variable {G L V Seg S E H : Type*} [RegionParser G L]

/-- The reverse of flatten-lift requires unique labels and empty adjacency
at unlabelled nodes. Parent links and support annotations survive unchanged. -/
theorem lift_flatten (t : SegCFG V Seg L) (ok : Faithful t) :
    SegCFG.lift t.region t.flatten = t := by
  have he : (SegCFG.lift t.region t.flatten).successors = t.successors := by
    funext v
    cases h : t.region.body.labelAt v with
    | none => simp [SegCFG.lift, h, ok.2 v h]
    | some a => simp [SegCFG.lift, h, flatten_successors_unique t ok.1 v a h]
  cases t
  exact congrArg (SegCFG.mk _) he

/-- Complete criterion for a particular proposed decomposition. -/
theorem parses_iff (g : G) (t : SegCFG V Seg L) :
    Parses g t ↔ valid g ∧ UniqueLabels t.region.body ∧
      LabelCover t.region (flat g) ∧ parse g t.region = t := by
  constructor
  · rintro ⟨hv, hf, eq⟩
    refine ⟨hv, hf.1, (lift_exists_iff ..).mp ⟨t, rfl, eq⟩, ?_⟩
    unfold parse
    rw [← eq]
    exact lift_flatten t hf
  · rintro ⟨hv, hu, hc, he⟩
    refine ⟨hv, ⟨hu, ?_⟩, ?_⟩
    · intro v h
      rw [← he]
      simp [parse, SegCFG.lift, h]
    · rw [← he]
      exact flatten_lift _ _ hc

/-- Parsing an overapproximation retains the unique live source and
every actual successor there. Feasibility of other edges is independent. -/
theorem parsed_step {g : G} {t : SegCFG V Seg L} (parsed : Parses g t)
    {T : TransitionSystem S L E H} {I} (tracks : Tracks g T I) {s es u}
    (hs : I s) (inside : T.pc s ∈ (flat g).internal) (step : T.step s es u) :
    ∃! v, t.region.body.labelAt v = some (T.pc s) ∧ T.pc u ∈ t.successors v := by
  have edge := (tracks _ _ _ hs inside step).1
  rw [← parsed.2.2] at edge
  obtain ⟨v, label, dst⟩ := edge
  exact ⟨v, ⟨label, dst⟩, fun w hw => parsed.2.1.1 w v _ hw.1 label⟩

theorem first_exit_sound {g : G} {T : TransitionSystem S L E H} {I}
    (tracks : Tracks g T I) (closed : ClosedExits g) :
    Sound T I (· ∈ (flat g).internal) (· ∈ (flat g).exits) := by
  have localStep : Local T (· ∈ (flat g).internal) I (fun t => T.pc t ∈ (flat g).exits) := by
    intro s es t inv inside step
    obtain ⟨edge, stay⟩ := tracks s es t inv inside step
    exact ⟨stay, closed _ _ edge⟩
  exact local_sound localStep (fun _ h => h) (fun _ h => h)

end Silmaril.Proofs.SSA.ControlFlow.Regions
