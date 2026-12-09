module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostReporterChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := { host := [.report] }
private def scratch := Comprehensions.expressionSlot
private def sentinel : Lists.Value := .scalar (.int 41)
private def seed := "prior".toUTF8.data
private def caller : State :=
  ({ iterators := [91, 91], reports := some #[seed] } : State).write scratch sentinel

private def run (source : String) (resolve : Lowering.Resolve.Profile := host)
    (state : State := caller) : Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) state (profile := resolve)).mapError .validation

private def restored (state : State) : Bool :=
  state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel

private def source := "def emit():\n  for x in [1, 2]:\n    error(x, ignored=x)\n  return error(\"é\"[0] + \"\\x00\")\nout = emit()\n"

private def expected := some #[seed, #[49], #[50], #[195, 0]]

private def success : Bool :=
  match run source with
  | .ok (.ok published state) => restored state && state.reports == expected &&
      published.exports.lookup "out" == some (.scalar .none)
  | _ => false

private def laterFailure : Bool :=
  match run (source ++ "def stop():\n  for x in [3, 4]:\n    error(x)\n    fail(\"stop\")\nstop()\n") with
  | .ok (.error (.runtime (.explicitFail _)) state) =>
      restored state && state.reports == some #[seed, #[49], #[50], #[195, 0], #[51]]
  | _ => false

#guard success
#guard laterFailure

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"def notify(x): return error(x)\n".toUTF8, []⟩, host⟩
private def consumer (body : String) : Loader.ConfiguredEntry :=
  ⟨⟨("load(\"producer.star\", \"notify\")\n" ++ body).toUTF8, [("producer.star", 0)]⟩, {}⟩

private def linked : Bool :=
  match Loader.prepareConfigured file #[producer, consumer "out = notify([1, \"two\"])\n"] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .ok published session => restored session.runtime &&
        session.runtime.reports == some #[seed, "[1, \"two\"]".toUTF8.data] &&
        published.exports.lookup "out" == some (.scalar .none)
    | _ => false
  | _ => false

#guard linked

private def noInheritance : Bool :=
  match Loader.prepareConfigured file #[producer, consumer "out = error(1)\n"] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "error"))))) => true
  | _ => false

#guard noInheritance

private def noHost : Bool :=
  match run "out = error(1)\n" {} with
  | .error (.validation (.expression (.lexical (.undefinedName "error")))) => true
  | _ => false

#guard noHost

#guard match runUtf8WithQuotedDefaults file "out = error(1)\n".toUTF8 host with
  | .ok (.error (.runtime .reportSinkMissing) state) => state.reports.isNone
  | _ => false

#guard match runUtf8WithQuotedDefaults file "out = error(x=1)\n".toUTF8 host with
  | .ok (.error (.runtime (.builtinArity (.host .report) 1 1 0)) state) => state.reports.isNone
  | _ => false

#guard match Builtins.Report.call ⟨[.list 0], []⟩ {} with
  | .error (.danglingAddress 0) state => state.reports.isNone
  | _ => false

#guard match Builtins.Report.call ⟨[.string "over budget"], []⟩
    { reports := some (Array.replicate Builtins.Report.limit seed) } with
  | .error (.reportLimit n) state => n == Builtins.Report.limit &&
      state.reports == some (Array.replicate Builtins.Report.limit seed)
  | _ => false

#guard match run "def error(x): return x\nout = error(1)\n" with
  | .ok (.ok published state) => state.reports == caller.reports &&
      published.exports.lookup "out" == some (.scalar (.int 1))
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.HostReporterChecks
