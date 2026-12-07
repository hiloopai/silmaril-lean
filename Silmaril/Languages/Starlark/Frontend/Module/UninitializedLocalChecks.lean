module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.UninitializedLocalChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def seed := "prior".toUTF8.data
private def caller : State := { printTrace := some #[seed], reports := some #[seed], iterators := [90, 90] }
private def run (source : String) : Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) caller
    (profile := { print := true, host := [.catchError] })).mapError .validation

private def runReads := "def operand():\n  print('before')\n  print(_slot7)\n  _slot7 = 1\ndef owned():\n  def inner(): return Count2\n  return Count2\n  Count2 = 1\ndef captured():\n  def inner(): return cell_3\n  return inner()\n  cell_3 = 1\ndef assigned():\n  x = None\n  return x\na = catch(operand)\nb = catch(owned)\nc = catch(captured)\nd = catch(assigned)\nprint('after')\n"

#guard match run runReads with
  | .ok (.ok published reached) =>
      published.exports.lookup "a" == some (.string "local variable _slot7 referenced before assignment") &&
      published.exports.lookup "b" == some (.string "local variable Count2 referenced before assignment") &&
      published.exports.lookup "c" == some (.string "local variable cell_3 referenced before assignment") &&
      published.exports.lookup "d" == some (.scalar .none) &&
      reached.printTrace == some #[seed, "before".toUTF8.data, "after".toUTF8.data] &&
      reached.reports == caller.reports && reached.iterators == caller.iterators
  | _ => false

#guard match run "def f(): return y\nout = catch(f)\ny = 1\n" with
  | .ok (.error (.runtime (.uninitialized ⟨.global, "y"⟩)) reached) => reached.printTrace == caller.printTrace
  | _ => false

#guard match run "def f(): return missing\nout = catch(f)\n" with
  | .error _ => true
  | _ => false

#guard match run "def f():\n  print('before')\n  return Late\n  Late = 1\nf()\nprint('unreached')\n" with
  | .ok (.error (.runtime (.uninitialized ⟨.local, "Late"⟩)) reached) =>
      reached.printTrace == some #[seed, "before".toUTF8.data] && reached.reports == caller.reports &&
      reached.iterators == caller.iterators
  | _ => false

#guard ["$expr0", "", "for", "while", "9x", "name with space", "é"].all fun name =>
  (Builtins.Catch.errorBytes? (.uninitialized ⟨.local, name⟩)).isNone

private def reachedFault (heap : Heap) (slot : Slot) (fault : Lists.Error) : Bool :=
  let binding : Binding := ⟨.local, "value"⟩
  let state := { caller with heap, slots := fun _ => some slot }
  match Builtins.Catch.finish (state.read (.bound binding)) with
  | .error err reached => err == fault && reached.heap == heap && reached.slots binding == some slot &&
      reached.printTrace == caller.printTrace && reached.reports == caller.reports &&
      reached.iterators == caller.iterators
  | _ => false

#guard reachedFault #[] (.owned 0) (.danglingAddress 0)
#guard reachedFault #[⟨.list [], false⟩] (.captured 0 true) (.wrongCellKind 0)

end Silmaril.Languages.Starlark.Frontend.Module.UninitializedLocalChecks
