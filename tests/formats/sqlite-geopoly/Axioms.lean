module

import all Silmaril.Formats.Sqlite.Geopoly.Polygon.Defs
import all Silmaril.Formats.Sqlite.Geopoly.Polygon.Thms
import all Silmaril.Proofs.Formats.Sqlite.Geopoly.Polygon
import all Silmaril.Formats.Sqlite.Geopoly.Thms
import all Silmaril.Proofs.Formats.Sqlite.Geopoly.Triangle
import all Silmaril.Formats.Sqlite.Geopoly.Defs
import all Silmaril.Formats.Sqlite.Geopoly.Sql.Defs
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := [
    `Silmaril.Formats.Sqlite.Geopoly.Defs,
    `Silmaril.Formats.Sqlite.Geopoly.Thms,
    `Silmaril.Formats.Sqlite.Geopoly.Polygon.Defs,
    `Silmaril.Formats.Sqlite.Geopoly.Polygon.Thms,
    `Silmaril.Proofs.Formats.Sqlite.Geopoly.Polygon,
    `Silmaril.Proofs.Formats.Sqlite.Geopoly.Triangle,
    `Silmaril.Formats.Sqlite.Geopoly.Sql.Defs]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let mut count : Nat := 0
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        count := count + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} uses unexpected axiom {ax}"
    if count == 0 then throwError "No declarations found in {mod}"
    logInfo m!"{mod}: audited {count} declarations"
