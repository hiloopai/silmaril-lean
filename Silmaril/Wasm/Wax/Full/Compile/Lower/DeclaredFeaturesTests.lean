module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Declared compact imports: regressions

`#![feature = "compact-import-section"]` enables compact import groups exactly as
`-X compact-import-section` does (upstream's `apply_declared_features`), and conflicts
with `-X compact-import-section=off`. Each expectation is the reference's own output: the
`wax` v0.3.0 release binary (SHA-256 `b30db250…7c9ed`), `wax p.wax -o p.wasm [-X …]`,
compared byte for byte, `name` and `target_features` sections included. Two guards check
that grouping is not over-enabled: without the declaration, and with only
`custom-descriptors` declared, imports stay single. Further sections pin repeated `-X`
settings (the last wins), the conflict at `compile` and `compileWat`, and the resolver's
flag directly.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.DeclaredFeaturesTests

meta section

open Pipeline

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let d := "0123456789abcdef".toList
    String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!])

def run (features : List (Feature × Bool)) (src : String) : String :=
  match compile { features } src.toUTF8 with
  | .ok b => hex b
  | .error e => "error: " ++ e.message

def declaredSrc : String := "#![feature = \"compact-import-section\"]\nimport \"env\" { memory m: i32 [1]; table t: &?func [1]; fn f(); }\n"
def plainSrc : String := "import \"env\" { memory m: i32 [1]; table t: &?func [1]; fn f(); }\n"
def mixedSrc : String := "#![feature = \"compact-import-section\"]\nimport \"a\" { memory m: i32 [1]; }\nimport \"b\" { table t: &?func [1]; fn g(); }\nimport \"a\" { fn f(); fn h(); }\n"
def singleSrc : String := "#![feature = \"compact-import-section\"]\nimport \"env\" { fn f(); }\n"
def cdonlySrc : String := "#![feature = \"custom-descriptors\"]\nimport \"env\" { memory m: i32 [1]; table t: &?func [1]; fn f(); }\n"

-- A group of three items under the declared feature (one compact group entry).
#guard run [] declaredSrc == "0061736d0100000001040160000002170103656e76007f03016d0200010174017000010166000000290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e0017046e616d6501040100016605040100017406040100016d"
-- The same with `-X compact-import-section` on as well: the same bytes.
#guard run [(.compactImportSection, true)] declaredSrc == "0061736d0100000001040160000002170103656e76007f03016d0200010174017000010166000000290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e0017046e616d6501040100016605040100017406040100016d"
-- Several modules and a group whose items share their descriptor.
#guard run [] mixedSrc == "0061736d010000000104016000000222030161016d0200010162007f02017401700001016700000161007e0000020166016800290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e001d046e616d65010a0300016701016602016805040100017406040100016d"
-- A single-item block stays a single import.
#guard run [] singleSrc == "0061736d0100000001040160000002090103656e760166000000290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e000b046e616d65010401000166"
-- The declared feature with the command line disabling it is upstream's `feature_conflict`.
#guard run [(.compactImportSection, false)] declaredSrc ==
  "error: This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
-- Not over-enabled: no declaration, and a different declared feature.
#guard run [] plainSrc == "0061736d01000000010401600000021c0303656e76016d02000103656e7601740170000103656e76016600000017046e616d6501040100016605040100017406040100016d"
#guard run [] cdonlySrc == "0061736d01000000010401600000021c0303656e76016d02000103656e7601740170000103656e760166000000250f7461726765745f6665617475726573012b12637573746f6d2d64657363726970746f72730017046e616d6501040100016605040100017406040100016d"

/-! ## Repeated `-X` settings: the last one wins

Upstream accepts a repeated `-X compact-import-section[=on|off]`, and the last setting
decides both the grouping and the conflict (`explicitly_disabled` reads the final setting).
Each expectation below is the reference's own output for the same command line. -/

def on_ : Feature × Bool := (.compactImportSection, true)
def off_ : Feature × Bool := (.compactImportSection, false)

-- Declared feature: `on, off` and `off, off` conflict; a final `on` groups.
#guard run [on_, off_] declaredSrc == "error: This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
#guard run [off_, off_] declaredSrc == "error: This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
#guard run [off_, on_] declaredSrc == "0061736d0100000001040160000002170103656e76007f03016d0200010174017000010166000000290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e0017046e616d6501040100016605040100017406040100016d"
#guard run [on_, off_, on_] declaredSrc == "0061736d0100000001040160000002170103656e76007f03016d0200010174017000010166000000290f7461726765745f6665617475726573012b16636f6d706163742d696d706f72742d73656374696f6e0017046e616d6501040100016605040100017406040100016d"
-- No declaration: the final setting alone decides.
#guard run [on_, off_] plainSrc == "0061736d01000000010401600000021c0303656e76016d02000103656e7601740170000103656e76016600000017046e616d6501040100016605040100017406040100016d"
#guard run [off_, on_] plainSrc == "0061736d0100000001040160000002170103656e76007f03016d020001017401700001016600000017046e616d6501040100016605040100017406040100016d"
#guard run [on_, off_, on_] plainSrc == "0061736d0100000001040160000002170103656e76007f03016d020001017401700001016600000017046e616d6501040100016605040100017406040100016d"

/-! ## The conflict at every public entry point

The check runs in `Lower.lowerModuleProv`, which `compile`, `compileWat` (both modes) and
`compileDecomp` all reach before anything is resolved or printed. The reference rejects
the conflict for WAT output too, in both `-f wat` and `-f wat --desugar`, with the same
message. -/

def runWat (mode : Wat.Mode) (features : List (Feature × Bool)) (src : String) : String :=
  match compileWat { features } mode src.toUTF8 with
  | .ok _ => "ok"
  | .error e => "error: " ++ e.message

#guard runWat .plain [off_] declaredSrc == "error: This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
#guard runWat .wax [off_] declaredSrc == "error: This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
#guard runWat .plain [] declaredSrc == "ok"

/-! ## The resolver's flag: enable only

`Resolve.Options.compactImports` only *enables* compact groups. `false` means "not enabled",
not "disabled on the command line": the resolver has no notion of an explicit disable. A
`(@feature "compact-import-section")` field enables the encoding as the declaration does.
The conflict with an explicit `=off` is enforced before resolution (above), so it cannot
reach the resolver through the public entry points. -/

def tu : Target.TTypeUse := (none, some ⟨#[], #[]⟩)
def groupedModule (feature : Bool) : Target.Text.Module :=
  { fields := (if feature then [.featureAnnotation "compact-import-section"] else []) ++
      [.importGroup1 "env" [("f", some "f", .func false tu), ("g", some "g", .func false tu)]] }

def groups (opts : Resolve.Options) (m : Target.Text.Module) : Option (List Target.ImportGroup) :=
  (Resolve.module_ opts m).toOption.map (·.encoding.importGroups)

#guard groups {} (groupedModule true) == some [.byModule 2]
#guard groups {} (groupedModule false) == some []
#guard groups { compactImports := true } (groupedModule false) == some [.byModule 2]
#guard groups { compactImports := true } (groupedModule true) == some [.byModule 2]

end

end Silmaril.Wasm.Wax.Full.Lower.DeclaredFeaturesTests
