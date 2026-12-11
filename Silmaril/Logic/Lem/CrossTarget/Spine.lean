module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Original developments linked under independent combined policies -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

/-- The check reads the actual class logs of this chain. The components
also identify its target. Earlier body checks use this policy's hooks. -/
structure Spine (t : Surface.Target) (ss : Sources) where
  policy : Rules
  types : Core.TypeModel
  classes : Component (Classes.Adapter.rules t) policy types
  qualifiedPart : Component (Numeric.Adapter.Constrained.rules t types) policy types
  hooks : Hooks (some policy) types
  source : SourceDevelopmentWith policy types ss

variable {t : Surface.Target} {ss : Sources}

abbrev Spine.development (d : Spine t ss) := d.source.development

abbrev Spine.world (d : Spine t ss) := d.development.world
abbrev Spine.exports (d : Spine t ss) := publicNames d.development.exports
abbrev Spine.jobs (d : Spine t ss) := d.development.files.jobs

theorem Spine.target_eq (d : Spine t ss) : d.policy.target = t :=
  d.classes.rules.1.symm

/-- Forget only Standard-specific preparation data. -/
abbrev Spine.standard (d : Standard.Linked t ss) : Spine t ss :=
  ⟨_, _, d.prepared.classes, d.prepared.qualifiedPart, d.prepared.hooks, d.source⟩

/-- Project both logs through the same embedding of Standard. -/
def Spine.ofCombined (p : Standard.Prepared t) {r} (incl : Component p.rules r p.types)
    (hooks : Hooks (some r) p.types) (d : SourceDevelopmentWith r p.types ss) : Spine t ss :=
  ⟨_, _, p.classes.trans incl, p.qualifiedPart.trans incl, hooks, d⟩

end Silmaril.Logic.Lem.CrossTarget
