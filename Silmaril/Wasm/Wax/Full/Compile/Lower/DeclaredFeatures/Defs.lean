module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
public import Silmaril.Wasm.Wax.Full.Options.Defs

@[expose] public section

/-! # Features declared by the module: compact imports

Upstream's typer applies every `#![feature = "…"]` of a module to the feature set before
anything reads it (`apply_declared_features`, `src/lib-wax/typing.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/typing.ml),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). `to_wasm` then decides compact import
groups from that set (`Feature.is_enabled features Compact_import_section`), so
`#![feature = "compact-import-section"]` groups an `import "m" { … }` block of two or more
items exactly as `-X compact-import-section` does. A declared feature that the command
line disables (`-X compact-import-section=off`) is an error (`feature_conflict`).

**The command line.** The last `-X compact-import-section[=on|off]` wins, for the grouping
and for the conflict, as upstream (`explicitly_disabled` reads the final setting; a repeated
setting is accepted). `Resolve.Options.compactImports` only enables groups: its `false`
means "not enabled", not "disabled". So the conflict is checked here, in lowering, which every
public entry point (`compile`, `compileWat`, `compileDecomp`) reaches before resolution.

The custom-descriptors feature is handled by `Lower.declaresCustomDescriptors` and
`Check.checkFeatures`; this module covers the compact-import-section feature only.
Declarations nested in a conditional are not applied, as upstream: only top-level
`#![…]` attributes count.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.DeclaredFeatures

/-- Whether the module declares `#![feature = name]` at top level. -/
def declares (m : Module Loc) (name : String) : Bool :=
  m.any fun f => match f.desc with
    | .moduleAnnotation attrs => attrs.any fun a =>
        a.name == "feature" && (stringValue? a.value).any (fun r => r.toOption == some name)
    | _ => false

/-- The last command-line setting of a feature, if any (`-X name[=on|off]`). -/
def cliSetting (features : List (Full.Feature × Bool)) (f : Full.Feature) : Option Bool :=
  (features.reverse.find? (·.1 == f)).map (·.2)

/-- Whether compact import groups are emitted: enabled on the command line, or declared by
the module. -/
def compactImportsOn (m : Module Loc) (cliCompact : Bool) : Bool :=
  cliCompact || declares m "compact-import-section"

/-- `feature_conflict` for the compact-import-section feature, with upstream's message. -/
def checkCompactImports (m : Module Loc) (features : List (Full.Feature × Bool)) :
    Except String Unit :=
  if declares m "compact-import-section" &&
      cliSetting features .compactImportSection == some false then
    .error "This module requires the compact-import-section feature, which is disabled on the command line; drop --feature compact-import-section=off."
  else .ok ()

end Silmaril.Wasm.Wax.Full.Lower.DeclaredFeatures
