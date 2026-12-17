module

public import Silmaril.Machine.HDD.FilesystemPrototype.Thms
import Silmaril.Machine.HDD.FilesystemPrototype.Examples.SqliteStage1

@[expose] public section

namespace Silmaril.Machine.HDD.FilesystemPrototype.Tests

open Silmaril.Machine.HDD.FilesystemPrototype
open Examples.SqliteStage1

def src : Path := ["src", "mem0.c"]

example : (Root.lookup? root ["VERSION"]).map File.byteLength = some 7 := by decide +kernel

example : (Root.fileSlice? root ["VERSION"] 0 7).map KBytes.toList =
    some [0x33, 0x2e, 0x35, 0x34, 0x2e, 0x31, 0x0a] := by decide +kernel

example : (Root.subtree root ["src"]).map (fun item => item.1) =
    [["mem0.c"], ["os_win.h"], ["random.c"], ["vxworks.h"]] := by decide +kernel

example : (Root.fileSlice? root src 0 4).map KBytes.toList =
    some [0x2f, 0x2a, 0x0a, 0x2a] := by decide +kernel

example : Root.fileSlice? root ["missing"] 0 1 = none := by decide +kernel

example : (Root.fileSlice? root ["VERSION"] 7 4).map KBytes.toList = some [] := by decide +kernel

end Silmaril.Machine.HDD.FilesystemPrototype.Tests
