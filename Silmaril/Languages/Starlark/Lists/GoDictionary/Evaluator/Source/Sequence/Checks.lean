module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.WriteChecks
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Thms
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.WriteChecks
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Defs

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

/-- Synthetic long-hash observation. The string collision uses real short hashes. -/
private def seed : TextHash.Seed := ⟨fun _ => 0x1234567812345678⟩

private def chain :=
  "d = {}\nout = d\nd[\"costarring\"] = [7]\nout[\"liquid\"] = [8]\n" ++
  "v = out[\"costarring\"]\nd[\"liquid\"] = v\n" ++
  "hit = \"liquid\" in out\nmiss = \"absent\" not in d\nout[\"éééééé\"] = v\nagain = d[\"éééééé\"]"

private def effects :=
  "d = {}\nout = d\nd[\"before\"] = [7]\nv = out[\"before\"]\nout[\"alias\"] = v\n"

private def laterRuntimeError :=
  effects ++ "failed = d[\"missing\"]\nd[\"unreached\"] = [999]"

private def laterRejection :=
  effects ++ "rejected = len in d\nd[\"unreached\"] = [999]"

private def canonicalCommands :=
  "d = {\"x\": 2}\ndef probe():\n  return len in d\n" ++
  "d[\"x\"] += 3\nout = [probe(), len in d, d[\"x\"]]"

private def paired (name source expected : String) : Control :=
  ⟨name, source, expected, expected, expected⟩

public def sequenceControls : List Control := [
  paired "sequenced write read and collision replacement through aliases" chain
    "{\"costarring\": [7], \"liquid\": [7], \"éééééé\": [7]}",
  paired "sequenced runtime failure after admitted effects" laterRuntimeError "missing key",
  ⟨"sequenced profile rejection after admitted effects", laterRejection,
    "{\"before\": [7], \"alias\": [7], \"unreached\": [999]}", "excluded key",
    "{\"before\": [7], \"alias\": [7], \"unreached\": [999]}"⟩,
  paired "canonical nested reads function body and augmentation" canonicalCommands "[False, False, 5]"]

#guard sequenceControls.all fun control =>
  match Frontend.Module.runUtf8 control.source.toUTF8, runUtf8 seed control.source.toUTF8 with
  | .ok canonical, .ok opted =>
    Source.observeModule canonical == control.canonical && Source.observeOptIn opted == control.evaluator &&
      (control.evaluator == "excluded key" || Source.sameResult canonical opted)
  | _, _ => false

-- The three successor rows share the value read from the first key. Both
-- published names retain the dictionary address, and both membership forms ran.
#guard
  match runUtf8 seed chain.toUTF8 with
  | .ok (.ok published state) =>
    match published.exports.lookup "out", published.exports.lookup "v" with
    | some (.dict address), some (.list listAddress) =>
      match state.heap[address]? with
      | some ⟨.dict rows, true⟩ =>
        decide (published.exports.lookup "d" = some (.dict address) ∧
          published.exports.lookup "hit" = some (.scalar (.bool true)) ∧
          published.exports.lookup "miss" = some (.scalar (.bool true)) ∧
          published.exports.lookup "again" = some (.list listAddress) ∧
          rows.map Entry.key = [.string "costarring", .string "liquid", .string "éééééé"] ∧
          rows.map Entry.value = List.replicate 3 (.list listAddress) ∧
          state.heap[listAddress]? = some ⟨.list [.scalar (.int 7)], true⟩)
      | _ => false
    | _, _ => false
  | _ => false

-- Both kinds of stop leave the previous rows and their shared value live.
-- The suffix's distinctive allocation is absent, and publication has not frozen the rows.
private def retained (state : State) : Bool :=
  state.heap.any (fun cell => match cell with
    | ⟨.dict [first, second], false⟩ =>
      decide (first.key = .string "before" ∧ second.key = .string "alias" ∧ first.value = second.value)
    | _ => false) &&
  !(state.heap.any fun cell => decide (cell.contents = .list [.scalar (.int 999)]))

#guard
  match runUtf8 seed laterRuntimeError.toUTF8, runUtf8 seed laterRejection.toUTF8 with
  | .ok (.error (.inl (.runtime (.missingKey (.string "missing")))) runtime),
    .ok (.error (.inr (.key (.builtin .len))) rejected) =>
    retained runtime && retained rejected && decide (runtime.heap = rejected.heap)
  | _, _ => false

private def owned := Modules.globalSlot "callerOwned"
private def unboxed := Modules.globalSlot "callerValue"

private def caller : State :=
  { heap := #[⟨.binding (some (.scalar (.int 41))), false⟩, ⟨.list [], false⟩]
    slots := fun binding => if binding = owned then some (.owned 0) else none
    bindings := fun binding => if binding = unboxed then some (.scalar (.int 42)) else none
    iterators := [1] }

private def callerRestored (source : String) : Bool := Id.run do
  let .ok parsed := Frontend.Module.parseUtf8 source.toUTF8 | return false
  let .ok checked := Modules.Resolve.resolve parsed.toCommands | return false
  let reached := match initializeModule checked.program (fun _ => none) seed checked.source caller with
    | .ok _ reached | .error _ reached => reached
  return decide (reached.slots owned = caller.slots owned ∧
    (reached.bindingValue owned).toOption = some (.scalar (.int 41)) ∧
    reached.bindings unboxed = caller.bindings unboxed ∧
    reached.slots (Modules.globalSlot "out") = none ∧ reached.iterators = caller.iterators)

#guard [chain, laterRuntimeError, laterRejection].all callerRestored

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence
