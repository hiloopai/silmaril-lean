module

import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Thms
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

/-- Synthetic long-hash observation. Both short collision words come from FNV-1a. -/
private def seed : TextHash.Seed := ⟨fun _ => 0x1234567812345678⟩

public structure Control where
  name : String
  source : String
  canonical : String
  evaluator : String
  oracle : String

private def paired (name source expected : String) : Control :=
  ⟨name, source, expected, expected, expected⟩

private def aliasSource :=
  "d = {}\nd[(\"éééééé\", 0)] = 7\nout = d[(\"éééééé\", -0.0)]"

private def mutatingKey :=
  "d = {\"x\": 1}\ndef key():\n  d[\"late\"] = 9\n"

private def deepKey :=
  (List.range 10).foldl (fun term _ => "(" ++ term ++ ",)") "\"éééééé\""

public def controls : List Control := [
  paired "mixed tuple alias" aliasSource "7",
  paired "real short collision" "d = {\"costarring\": 4, \"liquid\": 8}\nout = d[\"liquid\"]" "8",
  paired "member via alias" "d = {}\nd[(\"雪\", 2)] = 9\nout = (\"雪\", 2.0) in d" "True",
  paired "missing member" "d = {\"éééééé\": 8}\nout = \"abcdefxyz123\" in d" "False",
  paired "negative membership" "d = {}\nd[False] = 7\nout = 0 not in d" "True",
  paired "missing subscript" "d = {\"x\": 1}\nout = d[\"missing\"]" "missing key",
  paired "unhashable subscript" "d = {\"x\": 1}\nout = d[[]]" "unhashable list",
  paired "operand mutates reached dictionary"
    (mutatingKey ++ "  return \"late\"\nout = d[key()]") "9",
  paired "operand error after mutation"
    (mutatingKey ++ "  return {}[\"missing\"]\nout = d[key()]") "missing key",
  ⟨"pinned Go masks membership hash error", "d = {\"x\": 1}\nout = [] in d",
    "unhashable list", "unhashable list", "False"⟩,
  ⟨"excluded deep tuple", ("d = {}\nd[" ++ deepKey ++ "] = 1\nout = " ++ deepKey ++ " in d"),
    "True", "excluded key", "False"⟩,
  ⟨"excluded stored callable", "d = {\"x\": 2}\nd[len] = 1\nout = \"x\" in d",
    "True", "excluded rows", "True"⟩]

private def observePublished (published : Modules.Published) : String :=
  match published.exports.lookup "out" with
  | some (.scalar (.int value)) => toString value
  | some (.scalar (.bool true)) => "True"
  | some (.scalar (.bool false)) => "False"
  | _ => "unexpected publication"

private def observeModuleError : Modules.Error → String
  | .runtime (.missingKey (.string "missing")) => "missing key"
  | .runtime (.unhashableKey (.list _)) => "unhashable list"
  | _ => "unexpected runtime error"

private def observeCanonical (source : String) : String :=
  match Frontend.Module.runUtf8 source.toUTF8 with
  | .ok (.ok published _) => observePublished published
  | .ok (.error error _) => observeModuleError error
  | .error error => s!"intake rejected: {reprStr error}"

private def observeOptIn (source : String) : String :=
  match runUtf8 seed source.toUTF8 with
  | .ok (.ok published _) => observePublished published
  | .ok (.error (.inl error) _) => observeModuleError error
  | .ok (.error (.inr (.key _)) _) => "excluded key"
  | .ok (.error (.inr (.rows _)) _) => "excluded rows"
  | .ok (.error (.inr reason) _) => s!"unexpected exclusion: {reprStr reason}"
  | .error error => s!"intake rejected: {reprStr error}"

#guard controls.all (fun control =>
  observeCanonical control.source == control.canonical && observeOptIn control.source == control.evaluator)

-- Error reached after an operand effect retains that effect in the live record.
#guard
  match runUtf8 seed (mutatingKey ++ "  return {}[\"missing\"]\nout = d[key()]").toUTF8 with
  | .ok (.error (.inl (.runtime (.missingKey (.string "missing")))) reached) =>
    reached.heap.any fun cell => match cell.contents with
      | .dict entries => entries.any fun entry =>
        entry.key == .string "late" && entry.value == .scalar (.int 9)
      | _ => false
  | _ => false

-- Stale codes and duplicate live rows cannot produce a checked snapshot.
#guard
  let valid : Entry := ⟨.string "x", [.string "x"], .scalar (.int 1)⟩
  (Evaluator.build #[] seed [{ valid with keyCode := [.string "stale"] }]).isNone &&
    (Evaluator.build #[] seed [valid, valid]).isNone

-- A receiver error comes before checking a malformed or unsupported key.
#guard
  match Evaluator.lookup seed {} 0 (.list 1) with
  | .error (.runtime (.danglingAddress 0)) => true
  | _ => false

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
