module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.PrintChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def enabled : Lowering.Resolve.Profile := { print := true }
private def seed := "prior".toUTF8.data
private def caller : State := { printTrace := some #[seed], reports := some #[], iterators := [90, 90] }

private def run (source : String) (profile : Lowering.Resolve.Profile := enabled)
    (state : State := caller) : Except IntakeError (Modules.Result Published) :=
  do
    let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
    (Resolve.runModule parsed.toCommands (fun _ => none) state (profile := profile)).mapError .validation

#guard match run "out = print()\n" {} with
  | .error (.validation (.expression (.lexical (.undefinedName "print")))) => true
  | _ => false

#guard match run "out = print()\n" enabled {} with
  | .ok (.error (.runtime .printSinkMissing) reached) => reached.printTrace.isNone
  | _ => false

#guard match run "print(sep=None)\n" enabled {} with
  | .ok (.error (.runtime (.printSeparatorType (.scalar .none))) reached) => reached.printTrace.isNone
  | _ => false

private def ordered := "def mark(x):\n  print(x)\n  return x\ndef choose():\n  print('callee')\n  return print\nout = choose()(mark('first'), mark('second'), *[b'\\xff'], **{'sep': ':'})\nempty = print()\n"

#guard match run ordered with
  | .ok (.ok published reached) =>
      reached.printTrace == some #[seed, "callee".toUTF8.data, "first".toUTF8.data, "second".toUTF8.data,
        "first:second:".toUTF8.data.push 255, #[]] && reached.reports == caller.reports &&
      reached.iterators == caller.iterators && published.exports.lookup "out" == some (.scalar .none)
  | _ => false

#guard match run "def f(print): return print(2)\ndef outer(print):\n  def inner(): return print(3)\n  return inner()\na = f(abs)\nb = outer(abs)\ndef print(x): return -x\nc = print(4)\n" with
  | .ok (.ok published reached) => reached.printTrace == caller.printTrace &&
      published.exports.lookup "a" == some (.scalar (.int 2)) &&
      published.exports.lookup "b" == some (.scalar (.int 3)) &&
      published.exports.lookup "c" == some (.scalar (.int (-4)))
  | _ => false

#guard match run "print(print('first'), unexpected=0)\n" with
  | .ok (.error (.runtime (.printUnexpectedKeyword "unexpected")) reached) =>
      reached.printTrace == some #[seed, "first".toUTF8.data] && reached.iterators == caller.iterators
  | _ => false

#guard match run "print(print('first'), *0, **0)\n" with
  | .ok (.error (.runtime .invalidStarStar) reached) => reached.printTrace == some #[seed, "first".toUTF8.data]
  | _ => false

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"print('producer')\nemit = print\nquiet = abs\n".toUTF8, []⟩, enabled⟩
private def consumer (source : String) (profile : Lowering.Resolve.Profile := {}) : Loader.ConfiguredEntry :=
  ⟨⟨source.toUTF8, [("producer.star", 0)]⟩, profile⟩

#guard match Loader.prepareConfigured file #[producer, consumer "print('disabled')\n"] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "print"))))) => true
  | _ => false

private def linked := consumer "load('producer.star', 'emit', print='quiet')\nout = emit('consumer')\nshadow = print(-5)\n" enabled

#guard match Loader.prepareConfigured file #[producer, linked] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .ok published session => match graph.load 1 session with
      | .ok _ cached =>
          session.cache.map Prod.fst == [1, 0] && cached.cache.map Prod.fst == [1, 0] &&
          session.runtime.printTrace == some #[seed, "producer".toUTF8.data, "consumer".toUTF8.data] &&
          cached.runtime.printTrace == session.runtime.printTrace &&
          published.exports.lookup "out" == some (.scalar .none) &&
          published.exports.lookup "shadow" == some (.scalar (.int 5))
      | _ => false
    | _ => false
  | _ => false

#guard match Loader.prepareConfiguredWithBareTupleValues file #[producer,
    consumer "load('producer.star', 'emit')\nemit('before')\nfail('later')\n"] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .error (.initialization 1 (.runtime (.explicitFail _))) reached =>
        reached.cache.map Prod.fst == [0] &&
        reached.runtime.printTrace == some #[seed, "producer".toUTF8.data, "before".toUTF8.data]
    | _ => false
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.PrintChecks
