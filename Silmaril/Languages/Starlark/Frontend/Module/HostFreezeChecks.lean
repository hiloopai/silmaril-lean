module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.HostFreezeChecks

open Lists Functions Modules

private def file : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def host : Lowering.Resolve.Profile := { host := [.freeze, .report] }
private def scratch := Comprehensions.expressionSlot
private def sentinel : Lists.Value := .scalar (.int 41)
private def seed := "prior".toUTF8.data
private def caller : State :=
  ({ iterators := [90, 90], reports := some #[seed] } : State).write scratch sentinel

private def run (source : String) (resolve : Lowering.Resolve.Profile := host) :
    Except IntakeError (Modules.Result Published) := do
  let parsed ← (parseUtf8WithQuotedDefaults file source.toUTF8).mapError .frontend
  (Resolve.runModule parsed.toCommands (fun _ => none) caller (profile := resolve)).mapError .validation

private def retained (state : State) (reports : Array (Array UInt8)) : Bool :=
  state.iterators == caller.iterators && (state.bindingValue scratch).toOption == some sentinel &&
    state.reports == some reports

-- The frozen bit wins while the iterator is still active, and unwind
-- preserves the duplicate outer guards and the reached report.
#guard match run "victim = [4]\ndef f():\n  for x in victim:\n    error(x)\n    _freeze(victim)\n    victim.append(x)\nf()\n" with
  | .ok (.error (.runtime (.frozenListAppend address)) state) => retained state #[seed, #[52]] &&
      (state.heap[address]?.map fun c => (c.contents, c.frozen)) == some (.list [.scalar (.int 4)], true)
  | _ => false

-- Repeating Freeze on a frozen list does not re-enter its function child
-- through a later rebound local slot.
#guard match run "def f():\n  child = []\n  def get(): return child\n  box = [get]\n  _freeze(box)\n  child = [2]\n  _freeze(box)\n  child.append(3)\n  return child\nout = len(f())\n" with
  | .ok (.ok p state) => retained state #[seed] && p.exports.lookup "out" == some (.scalar (.int 2))
  | _ => false

#guard match run "out = _freeze([])\n" {} with
  | .error (.validation (.expression (.lexical (.undefinedName "_freeze")))) => true
  | _ => false

#guard match run "out = freeze([])\n" with
  | .error (.validation (.expression (.lexical (.undefinedName "freeze")))) => true
  | _ => false

private def producer : Loader.ConfiguredEntry :=
  ⟨⟨"def seal(x): return _freeze(x)\n".toUTF8, []⟩, host⟩
private def consumer (body : String) : Loader.ConfiguredEntry :=
  ⟨⟨("load(\"producer.star\", \"seal\")\n" ++ body).toUTF8, [("producer.star", 0)]⟩, {}⟩

#guard match Loader.prepareConfigured file #[producer, consumer "x = []\nout = seal(x)\nx.append(1)\n"] with
  | .ok graph => match graph.load 1 { runtime := caller } with
    | .error (.initialization 1 (.runtime (.frozenListAppend _))) session => retained session.runtime #[seed]
    | _ => false
  | _ => false

#guard match Loader.prepareConfigured file #[producer, consumer "out = _freeze([])\n"] with
  | .error (.intake 1 (.validation (.expression (.lexical (.undefinedName "_freeze"))))) => true
  | _ => false

private def freeze (v : Lists.Value) : Meaning Lists.Value := Builtins.Freeze.call ⟨[v], []⟩
private def graph : State := { caller with heap := #[⟨.list [.dict 1, .list 0], false⟩,
  ⟨.dict [⟨.string "back", [.string "back"], .list 0⟩], false⟩, ⟨.list [], false⟩] }

#guard match freeze (.list 0) graph with
  | .ok (.list 0) next => retained next #[seed] && next.heap.size == graph.heap.size &&
      next.heap.map Cell.contents == graph.heap.map Cell.contents &&
      next.heap.map Cell.frozen == #[true, true, false]
  | _ => false

private def many (size : Nat) : State := { caller with heap := Array.replicate size ⟨.list [], false⟩ }
private def wide (count : Nat) : State := { caller with heap := #[⟨.list (List.replicate count (.scalar .none)), false⟩] }

#guard match freeze (.list 0) (many 128), freeze (.list 0) (many 129), freeze (.scalar .none) (many 129) with
  | .ok (.list 0) inLimit, .error (.freezeHeapLimit 129) over, .ok (.scalar .none) inert =>
      inLimit.heap[0]?.any Cell.frozen && over.heap == (many 129).heap && inert.heap == over.heap
  | _, _, _ => false

#guard match freeze (.list 0) (wide 1024), freeze (.list 0) (wide 1025), freeze (.dict 511) caller with
  | .ok (.list 0) inLimit, .error (.freezeFieldLimit 1025) over, .error (.danglingAddress 511) missing =>
      inLimit.heap[0]?.any Cell.frozen && over.heap == (wide 1025).heap && retained missing #[seed]
  | _, _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module.HostFreezeChecks
