module

import Silmaril.Languages.Starlark.Lists.GoSet.Checks
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs
import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Lists.GoSet.Checks
meta import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Defs

open Silmaril.Languages.Starlark.Lists.GoSet
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Frontend.Module (runUtf8)

-- The storage prerequisite does not enable a source universal.
#guard match runUtf8 "out = set()\n".toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

/-- Only format individual members through the existing checked renderer.
There is deliberately no checked `set([...])` formatter in this fixture. -/
public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let .ok snapshots := orderSnapshots | throw (IO.userError "set storage fixture failed")
  for (name, elements) in snapshots do
    let texts ← elements.mapM fun element => do
      let .ok rendered := stringRenderIn fixtureHeap .repr element |
        throw (IO.userError s!"cannot render {name} member")
      let some bytes := rendered.stringBytes? | throw (IO.userError "expected bytes")
      let some text := String.fromUTF8? ⟨bytes⟩ | throw (IO.userError "expected UTF-8 member repr")
      pure text
    IO.FS.writeFile (dir / (name ++ ".members")) (String.intercalate "\n" texts)
