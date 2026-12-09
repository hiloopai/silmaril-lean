module

import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Checks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

open Silmaril.Languages.Starlark.Lists.GoSet.Runtime (snapshots)
open Silmaril.Languages.Starlark.Functions.Builtins (stringRenderIn)
open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)

#guard match runUtf8 "out = set()\n".toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 "def set(x):\n    return x\nout = set(17)\n".toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.scalar (.int 17))
  | _ => false

/-- Export individual scalar member bytes observed from the new heap cells.
This fixture does not render the set value itself. -/
public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let some rows := snapshots | throw (IO.userError "set heap fixture failed")
  for (name, values) in rows do
    let members ← values.mapM fun value => do
      let .ok rendered := stringRenderIn #[] .repr value |
        throw (IO.userError s!"no member rendering for {name}")
      let some bytes := rendered.stringBytes? | throw (IO.userError "expected string bytes")
      let some text := String.fromUTF8? ⟨bytes⟩ | throw (IO.userError "expected scalar text")
      pure text
    IO.FS.writeFile (dir / (name ++ ".members")) (String.intercalate "\n" members)
