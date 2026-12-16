module

meta import Lean.Elab.Command

/-!
Run from either checkout with its own Lake. List non-internal constants
by owning module, including constructors, projections and instances.
The target is read at the ordinary client visibility level.
-/

open Lean

run_cmd do
  let source ← (System.FilePath.mk "SSA/Std/MetaRewrite.lean").pathExists
  let root := if source then `SSA else `Silmaril.SSA.Krishnaswami
  let imports := if source then #[`SSA, `SSA.Std.MetaRewrite] else #[`Silmaril.SSA.CSLAudit.Thms]
  let env ← importModules (imports.map fun n => { module := n }) {}
    (level := if source then .private else .exported)
  for m in env.header.modules, data in env.header.moduleData do
    unless root.isPrefixOf m.module && m.hasData do continue
    for c in data.constants do
      if c.name.isInternalDetail then continue
      unless env.contains c.name do throwError "Missing {c.name} in imported environment"
      IO.println s!"{m.module}\t{c.name}"
