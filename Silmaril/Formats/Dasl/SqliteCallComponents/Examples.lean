module

import Silmaril.Formats.Dasl.Wire.Canonical.Defs

/-! End-to-end fixture for the standalone generator and the DASL wire driver. -/

namespace Silmaril.Formats.Dasl.SqliteCallComponents

-- Stage the exact replay inputs. This also lets the scope checker attribute changes
-- to the standalone scripts and JSON fixtures to this one Lean target.
private def inputs : List (System.FilePath × String) :=
  [ ("generate.py",
      include_str "../../../../tools/sqlite-call-components/generate.py")
  , ("sqlite_profile.py",
      include_str "../../../../tools/sqlite-call-components/sqlite_profile.py")
  , ("inventory_evidence.py",
      include_str "../../../../tools/sqlite-call-components/inventory_evidence.py")
  , ("test_generate.py",
      include_str "../../../../tools/sqlite-call-components/test_generate.py")
  , ("replay.sh",
      include_str "../../../../tools/sqlite-call-components/replay.sh")
  , ("ValueWire.lean",
      include_str "../../../../tools/sqlite-call-components/ValueWire.lean")
  , ("fixtures/graph.value.json",
      include_str "../../../../tools/sqlite-call-components/fixtures/graph.value.json")
  , ("fixtures/graph.evidence.json",
      include_str "../../../../tools/sqlite-call-components/fixtures/graph.evidence.json")
  ]

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let tools := dir / "tools" / "sqlite-call-components"
  IO.FS.createDirAll (tools / "fixtures")
  for (path, source) in inputs do
    IO.FS.writeFile (tools / path) source
  let _ ← IO.Process.run {
    cmd := "python3"
    args := #["-B", "-m", "unittest", "discover", "-s", tools.toString]
  }
  let output := dir / "replay"
  let _ ← IO.Process.run {
    cmd := "bash"
    args := #[(tools / "replay.sh").toString, output.toString]
    env := #[("WIRE", some "0"), ("PYTHONPATH", some tools.toString)]
  }
  let files ← (output / "fixture").readDir
  let values := (files.filter (·.fileName.endsWith ".value.json")).map (·.path.toString)
  unless values.size == 22 do
    throw (IO.userError s!"expected 22 generated views, got {values.size}")
  let lean ← IO.appPath
  let result ← IO.Process.run {
    cmd := lean.toString
    args := #["-DautoImplicit=false", "-DwarningAsError=true", "--run",
      (tools / "ValueWire.lean").toString, "--verify"] ++ values
  }
  IO.print result

end Silmaril.Formats.Dasl.SqliteCallComponents
