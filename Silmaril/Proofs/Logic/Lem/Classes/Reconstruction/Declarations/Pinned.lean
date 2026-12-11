module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Examples
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Examples
public import Silmaril.Logic.Lem.Classes.Adapter.TargetValues.Thms
import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Replay
import Silmaril.Logic.Lem.Shallow.Checkpoint.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
open Elaboration (Component Rules Hooks SourceDevelopmentWith linkFilesWith)
open scoped Shallow
set_option maxRecDepth 48000

variable {t : Surface.Target} {r : Rules} {ss : Elaboration.Sources}
    (p : Standard.Prepared t) (inc : Component p.rules r p.types) (h : Hooks (some r) p.types)

private def rows (b : SourceDevelopmentWith r p.types ss) :=
  let d := CrossTarget.Spine.ofCombined p inc h b
  (Examples.declarations b).map fun a =>
    (Replay.read p inc (a.rules (d := d)) (a.types (d := d))
      a.install.extension a.scope a.decl a.pub 512 h).val.map Examples.slots

private theorem rows_eq (b : SourceDevelopmentWith r p.types ss) :
    rows p inc h b = Examples.observedWith p inc h b :=
  List.map_congr_left (fun _ _ => congrArg (Option.map Examples.slots) (Replay.read ..).property)

-- Replay the stored parse. The original file equation and equality of
-- the hooks identify the development without reducing the link twice.
private def run (b : SourceDevelopmentWith r p.types ss) :=
  (linkFilesWith r p.types h b.inputs).toOption.map fun x => rows p inc h ⟨b.inputs, b.parsed, x⟩

private theorem transfer (b : SourceDevelopmentWith r p.types ss)
    (ok : linkFilesWith r p.types h b.inputs = .ok b.development)
    {h' : Hooks (some r) p.types} (same : h' = h) {xs}
    (checked : run p inc h' b = some xs) : Examples.observedWith p inc h b = xs := by
  rw [same] at checked
  unfold run at checked
  rw [ok] at checked
  exact (rows_eq p inc h b).symm.trans (Option.some.inj checked)

private theorem link_ok (files : Shallow.Parsed ss) (ok) :
    let b := files.link r p.types h ok
    linkFilesWith r p.types h b.inputs = .ok b.development :=
  (Shallow.success _ ok).property

open Recursion.Nominal
open Binary.Classes2 (prepared std inputs)
attribute [local irreducible] prepared Binary.Classes2.source Adapter.TargetValues.project

variable (isa : Bool)

private def binaryHooks :=
  (Binary.extend (prepared isa) (.refl _) (Replay.adapter (prepared isa))).hooks

private theorem binary_eq : binaryHooks isa = (Binary.adapter (prepared isa)).hooks := by
  rw [binaryHooks, Replay.adapter_eq]; rfl

private theorem linked :
    linkFilesWith _ (prepared isa).types (Binary.adapter (prepared isa)).hooks
      (Binary.Classes2.source isa).inputs = .ok (Binary.Classes2.source isa).development := by
  unfold Binary.Classes2.source
  exact link_ok (prepared isa) (Binary.adapter (prepared isa)).hooks inputs _

public theorem classes2 :
    Examples.observedWith (prepared isa) (std isa) (Binary.adapter (prepared isa)).hooks (Binary.Classes2.source isa) =
      [some [], some [], some [some 0], some [some 0], some []] ++ List.replicate 5 (some [some 0]) :=
  transfer (prepared isa) (std isa) _ (Binary.Classes2.source isa)
    (linked isa) (binary_eq isa) (by cases isa <;> lem_rfl)

open Adapter.TargetValues (project) in
public theorem classes3 : Examples.observed (project isa) =
    [some [], some [some 0], some [],
      if isa then some [some 0, none, none, some 1] else some [some 0, some 1, none, none]] :=
  let p := (project isa).prepared
  transfer p (.refl _) p.hooks (project isa).source
    (Shallow.Checkpoint.source_iff.mp (Adapter.TargetValues.linked isa)).2
    (congrArg Elaboration.Adapter.hooks (Replay.adapter_eq p)) (by cases isa <;> lem_rfl)

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
