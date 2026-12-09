module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostMatchesChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := { host := [.matches, .report] }
private def scratch := Comprehensions.expressionSlot
private def sentinel : Lists.Value := .scalar (.int 41)
private def seed := "prior".toUTF8.data
private def caller : State :=
  ({ iterators := [91, 91], reports := some #[seed] } : State).write scratch sentinel

private def run (source : String) (resolve : Lowering.Resolve.Profile := host) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) caller (profile := resolve)).mapError .validation

private def retained (state : State) (reports : Array (Array UInt8)) : Bool :=
  state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel &&
    state.reports == some reports

private def operand := "events = []
def mark(n, v):
  events.append(n)
  error(n)
  return v
"

#guard match run (operand ++ "out = matches(str=mark(1, \"xxa+\"), pattern=mark(2, \"a\\\\+$\"))\n") with
  | .ok (.ok p state) => p.exports.lookup "out" == some (.scalar (.bool true)) &&
      retained state #[seed, #[49], #[50]]
  | _ => false

#guard match run (operand ++ "out = matches(mark(1, 7), other=mark(2, \"x\"))\n") with
  | .ok (.error (.runtime (.matchesType .pattern false (.scalar (.int 7)))) state) =>
      retained state #[seed, #[49], #[50]]
  | _ => false

#guard match run (operand ++ "out = matches(mark(1, \"[\"), fail(\"earlier\"), other=mark(2, \"x\"))\n") with
  | .ok (.error (.runtime (.explicitFail payload)) state) =>
      payload == "fail: earlier".toUTF8.data && retained state #[seed, #[49]]
  | _ => false

#guard match run "out = matches(\"a\", \"a\")\n" {} with
  | .error (.validation (.expression (.lexical (.undefinedName "matches")))) => true
  | _ => false

#guard match run "def matches(a, b): return 19\nout = matches(\"a\", \"a\")\n" with
  | .ok (.ok p state) => p.exports.lookup "out" == some (.scalar (.int 19)) && retained state #[seed]
  | _ => false

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"def has(p, s): return matches(p, s)\n".toUTF8, []⟩, host⟩
private def consumer (body : String) : Loader.ConfiguredEntry :=
  ⟨⟨("load(\"producer.star\", \"has\")\n" ++ body).toUTF8, [("producer.star", 0)]⟩, {}⟩

#guard match Loader.prepareConfigured file #[producer, consumer "out = has(\"^.$\", \"🌱\")\n"] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .ok p session => retained session.runtime #[seed] &&
        p.exports.lookup "out" == some (.scalar (.bool true))
    | _ => false
  | _ => false

#guard match Loader.prepareConfigured file #[producer, consumer "out = matches(\"a\", \"a\")\n"] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "matches"))))) => true
  | _ => false

#guard match Builtins.Matches.result ⟨[.string "a*+", .string "a"], []⟩ with
  | .error (.regexInvalid .nestedRepeat) => true
  | _ => false

#guard match Builtins.Matches.result ⟨[.string "a|b", .string "a"], []⟩ with
  | .error (.regexUnsupported '|') => true
  | _ => false

#guard match Builtins.Matches.result
    ⟨[.string "a", .string (String.ofList (List.replicate 4097 'a'))], []⟩ with
  | .error (.regexByteLimit .str 4097) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.HostMatchesChecks
