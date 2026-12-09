module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Wax compiler options that change the accepted language

The two options of the `wax` 0.3.0 command line (`src/bin/main.ml`) that change which programs
are accepted, as opposed to how output is printed:

* `-D NAME[=VALUE]` / `--define` (`Wax_wasm.Cond_specialize.parse_define`): bindings used to
  specialize `#[if(...)]` conditionals right after parsing. The front end
  (`Silmaril.Wasm.Wax.Full.Parse`) applies them.
* `-X NAME[=on|off]` / `--feature` (`Wax_utils.Feature`): language features, consulted by the
  typer and the Wasm conversion, never by the parser. They are carried here so that the
  lowering consumes the same option record.

Debug, formatting, colour, source-map and folding options are output concerns and not modelled.
-/

namespace Silmaril.Wasm.Wax.Full

/-- `Wax_utils.Feature.t`. -/
inductive Feature where
  | customDescriptors
  | compactImportSection
  deriving DecidableEq, Repr, Inhabited

namespace Feature

/-- `Feature.all`, in upstream order. -/
def all : List Feature := [.customDescriptors, .compactImportSection]

/-- `Feature.name`: the command-line name. -/
def name : Feature → String
  | .customDescriptors => "custom-descriptors"
  | .compactImportSection => "compact-import-section"

/-- `Feature.enabled_by_default`: both proposals are off by default. -/
def enabledByDefault : Feature → Bool
  | .customDescriptors => false
  | .compactImportSection => false

/-- `Feature.of_name`. -/
def ofName (s : String) : Option Feature := all.find? (·.name == s)

/-- Split at the first `=`, as `String.index_opt s '='` does upstream. -/
def splitFirstEq (s : String) : String × Option String :=
  match s.splitOn "=" with
  | n :: v :: rest => (n, some ("=".intercalate (v :: rest)))
  | _ => (s, none)

/-- `Feature.parse_spec`: `NAME`, `NAME=on|true|yes` enable; `NAME=off|false|no` disable. -/
def parseSpec (s : String) : Except String (Feature × Bool) :=
  let (nm, value) := splitFirstEq s
  match ofName nm, value.getD "on" with
  | none, _ =>
    .error s!"Unknown feature '{nm}'. Known features: {", ".intercalate (all.map name)}."
  | some t, "on" | some t, "true" | some t, "yes" => .ok (t, true)
  | some t, "off" | some t, "false" | some t, "no" => .ok (t, false)
  | some _, _ => .error s!"Malformed feature spec '{s}'; expected NAME, NAME=on, or NAME=off."

end Feature

/-- `Cond_specialize.value`: the value bound to a condition variable by `-D`. A string value is
the argument's bytes (an OCaml string; a command-line argument need not be UTF-8). -/
inductive CondValue where
  | bool (b : Bool)
  | version (major minor patch : Nat)
  | string (bytes : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- The language-affecting options of one `wax` invocation, in command-line order (later
entries win, as upstream). -/
structure Options where
  /-- `-D` bindings, already parsed by `Cond_specialize.parse_define`. -/
  defines : List (String × CondValue) := []
  /-- `-X` feature settings, already parsed by `Feature.parse_spec`. -/
  features : List (Feature × Bool) := []
  deriving DecidableEq, Repr, Inhabited

/-- `Feature.configure specs` read as a predicate: the last setting of `f` wins, otherwise its
default. A module may additionally enable a feature with `#![feature = "…"]`; that is the
typer's business. -/
def Options.featureEnabled (o : Options) (f : Feature) : Bool :=
  o.features.foldl (fun acc (g, b) => if g == f then b else acc) f.enabledByDefault

end Silmaril.Wasm.Wax.Full
