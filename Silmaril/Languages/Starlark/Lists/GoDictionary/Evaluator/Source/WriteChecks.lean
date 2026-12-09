module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Checks
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Thms
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

private def seed : TextHash.Seed := ⟨fun _ => 0x1234567812345678⟩

private def paired (name source expected : String) : Control :=
  ⟨name, source, expected, expected, expected⟩

private def operands :=
  "d = {\"anchor\": 1}\nout = d\n" ++
  "def rhs():\n  d[\"rhs\"] = [7]\n  return d[\"rhs\"]\n" ++
  "def receiver():\n  d[\"receiver\"] = d[\"rhs\"]\n  return out\n" ++
  "def key():\n  d[\"key\"] = d[\"receiver\"]\n  return \"new\"\n" ++
  "receiver()[key()] = rhs()"

private def frozenOperands :=
  "load(\"fixture\", \"frozen\")\ntrace = {}\n" ++
  "def rhs():\n  trace[\"rhs\"] = [7]\n  return trace[\"rhs\"]\n" ++
  "def receiver():\n  trace[\"receiver\"] = trace[\"rhs\"]\n  return frozen\n" ++
  "def key():\n  trace[\"key\"] = trace[\"receiver\"]\n"

private def frozenWrite := frozenOperands ++ "  return []\nreceiver()[key()] = rhs()"
private def keyFailure := frozenOperands ++ "  return {}[\"missing\"]\nreceiver()[key()] = rhs()"

public def writeControls : List Control := [
  paired "write after three ordered operand effects" operands
    "{\"anchor\": 1, \"rhs\": [7], \"receiver\": [7], \"key\": [7], \"new\": [7]}",
  paired "replace short-hash collision"
    "d = {\"costarring\": 4, \"liquid\": 8}\nout = d\nd[\"liquid\"] = 9"
    "{\"costarring\": 4, \"liquid\": 9}",
  paired "replace seeded tuple alias and retain float key bits"
    "d = {}\nout = d\nd[(\"éééééé\", -0.0)] = 7\nd[\"tail\"] = 8\nd[(\"éééééé\", 0)] = 9"
    "{(\"éééééé\", f64:9223372036854775808): 9, \"tail\": 8}",
  paired "insert after physical snapshot growth"
    ("d = {\"a\": 1, \"b\": 2, \"c\": 3, \"d\": 4, \"e\": 5, \"f\": 6, \"g\": 7, \"h\": 8}\n" ++
      "out = d\nd[\"éééééé\"] = [9]")
    "{\"a\": 1, \"b\": 2, \"c\": 3, \"d\": 4, \"e\": 5, \"f\": 6, \"g\": 7, \"h\": 8, \"éééééé\": [9]}",
  paired "open write reaches unhashable key" "d = {}\nd[[]] = 7" "unhashable list",
  paired "frozen guard beats key validation after operand effects" frozenWrite "frozen write",
  paired "key operand error beats frozen guard" keyFailure "missing key",
  ⟨"excluded write key", "d = {}\nout = 7\nd[len] = 8", "7", "excluded key", "7"⟩,
  ⟨"excluded snapshot rows on write", "d = {}\nd[len] = 8\nout = 7\nd[\"x\"] = 2",
    "7", "excluded rows", "7"⟩,
  ⟨"excluded augmented write", "d = {\"x\": 2}\nout = d\nd[\"x\"] += 3",
    "{\"x\": 5}", "excluded command", "{\"x\": 5}"⟩]

private def render (heap : Heap) : Nat → Value → String
  | 0, _ => "<depth>"
  | _ + 1, .scalar (.int value) => toString value
  | _ + 1, .scalar (.bool value) => if value then "True" else "False"
  | _ + 1, .scalar (.float bits) => s!"f64:{bits.toNat}"
  | _ + 1, .string text => reprStr text
  | depth + 1, .list address =>
    match heap[address]? with
    | some ⟨.list fields, _⟩ => "[" ++ String.intercalate ", " (fields.map (render heap depth)) ++ "]"
    | _ => "<list>"
  | depth + 1, .tuple address =>
    match heap[address]? with
    | some ⟨.tuple fields _, _⟩ =>
      "(" ++ String.intercalate ", " (fields.map (render heap depth)) ++ (if fields.length = 1 then ",)" else ")")
    | _ => "<tuple>"
  | depth + 1, .dict address =>
    match heap[address]? with
    | some ⟨.dict rows, _⟩ =>
      "{" ++ String.intercalate ", " (rows.map fun entry =>
        render heap depth entry.key ++ ": " ++ render heap depth entry.value) ++ "}"
    | _ => "<dict>"
  | _, _ => "<value>"

public def observeModule : Modules.Result Modules.Published → String
  | .ok published state =>
    (published.exports.lookup "out").elim "unexpected publication" (render state.heap 12)
  | .error (.runtime (.frozen _)) _ => "frozen write"
  | .error (.runtime (.missingKey (.string "missing"))) _ => "missing key"
  | .error (.runtime (.unhashableKey (.list _))) _ => "unhashable list"
  | .error error _ => s!"unexpected error: {reprStr error}"

public def observeOptIn (res : Result Modules.Published) : String :=
  match res.toCanonical with
  | some canonical => observeModule canonical
  | none =>
    match res with
    | .error (.inr (.key _)) _ => "excluded key"
    | .error (.inr (.rows _)) _ => "excluded rows"
    | .error (.inr .terminalAssignment) _ => "excluded command"
    | _ => "unexpected exclusion"

private def fixtureCatalog (label : String) : Option Modules.Published :=
  if label = "fixture" then some ⟨[("frozen", .dict 0)]⟩ else none

private def fixtureState : State := { heap := #[⟨.dict [], true⟩] }

private def runBoth (source : String) : Option (Modules.Result Modules.Published × Result Modules.Published) := do
  if source.startsWith "load(" then
    let parsed ← (Frontend.Module.parseUtf8 source.toUTF8).toOption
    let checked ← (Modules.Resolve.resolve parsed.toCommands).toOption
    let canonical ← (Modules.Resolve.runModule parsed.toCommands fixtureCatalog fixtureState).toOption
    return (canonical, initializeModule checked.program fixtureCatalog seed checked.source fixtureState)
  else
    return (← (Frontend.Module.runUtf8 source.toUTF8).toOption, ← (runUtf8 seed source.toUTF8).toOption)

private def sameStore (left right : State) : Bool :=
  decide (left.heap = right.heap ∧ left.iterators = right.iterators)

public def sameResult (canonical : Modules.Result Modules.Published) (opted : Result Modules.Published) : Bool :=
  match canonical, opted.toCanonical with
  | .ok a left, some (.ok b right) => decide (a.exports = b.exports) && sameStore left right
  | .error a left, some (.error b right) => decide (a = b) && sameStore left right
  | _, _ => false

#guard writeControls.all fun control =>
  match runBoth control.source with
  | some (canonical, opted) =>
    observeModule canonical == control.canonical && observeOptIn opted == control.evaluator &&
      (control.evaluator.startsWith "excluded " || sameResult canonical opted)
  | none => false

-- All four rows refer to the one allocated list. Both published names keep
-- the original dictionary address, so the one write updates both aliases.
#guard
  match runBoth operands with
  | some (_, .ok published state) =>
    match published.exports.lookup "out" with
    | some (.dict address) =>
      decide (published.exports.lookup "d" = some (.dict address)) &&
        (match state.heap[address]? with
        | some ⟨.dict (_ :: first :: rest), true⟩ =>
          match first.value with
          | .list listAddress => decide (state.heap[listAddress]? = some ⟨.list [.scalar (.int 7)], true⟩ ∧
              rest.map Entry.value = List.replicate 3 first.value)
          | _ => false
        | _ => false)
    | _ => false
  | _ => false

-- The rejected write keeps the frozen cell and the effects of all three
-- operands. The earlier key-expression error retains those effects too.
private def retained (source : String) : Bool :=
  match runBoth source with
  | some (_, .error (.inl _) state) =>
    decide (state.heap[0]? = some ⟨.dict [], true⟩) &&
      state.heap.any fun cell =>
        match cell.contents with
        | .dict rows => decide (rows.map Entry.key = [.string "rhs", .string "receiver", .string "key"])
        | _ => false
  | _ => false

#guard retained frozenWrite && retained keyFailure

-- A terminal command starts outside iteration. Exercise a reached active
-- iterator directly, with the same invalid key on the frozen and open paths.
#guard
  let state : State := { heap := #[⟨.dict [], false⟩], iterators := [0] }
  let frozen : State := { state with heap := #[⟨.dict [], true⟩] }
  let key := Value.list 99
  let value := Value.scalar (.int 7)
  match Write.apply seed (.dict 0) key value state, Write.apply seed (.dict 0) key value frozen,
      writeDict 0 key value state, writeDict 0 key value frozen with
  | .error (.runtime (.activeIteration 0)) s, .error (.runtime (.frozen 0)) f,
    .error (.activeIteration 0) cs, .error (.frozen 0) cf =>
    sameStore s cs && sameStore f cf && sameStore s state && sameStore f frozen
  | _, _, _, _ => false

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
