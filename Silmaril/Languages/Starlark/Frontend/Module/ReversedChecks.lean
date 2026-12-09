module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.ReversedChecks

open Lists Functions Modules

-- Exact pinned calls from builtins.star:77 and string.star:429 in out assignments.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"arity_extra", "out = reversed(None, 2)\n",
     "shared", none, none, "reversed: got 2 arguments, want 1", none⟩, some (.builtinArity .reversed 1 1 2)⟩,
  ⟨⟨"arity_missing", "out = reversed()\n",
     "shared", none, none, "reversed: got 0 arguments, want 1", none⟩, some (.builtinArity .reversed 1 1 0)⟩,
  ⟨⟨"byte_elems", "out = reversed(\"éx\".elems())\n",
     "shared", some "[\"x\", \"\\xa9\", \"\\xc3\"]", none, "", none⟩, none⟩,
  ⟨⟨"corpus_inventory", r#"rows = [("core", 42), ("cache", 5), ("fallback", -42)]
out = [(name, size) for name, size in reversed(rows)]
"#,
     "shared", some "[(\"fallback\", -42), (\"cache\", 5), (\"core\", 42)]", none, "", none⟩, none⟩,
  ⟨⟨"corpus_list", "out = reversed([1, 144, 81, 16])\n",
     "shared", some "[16, 81, 144, 1]", none, "", none⟩, none⟩,
  ⟨⟨"corpus_string", "out = reversed(\"abc\")\n",
     "shared", none, none, "reversed: for parameter 1: got string, want iterable", none⟩, some (.builtinType .reversed (.string "abc"))⟩,
  ⟨⟨"descending_range", "out = reversed(range(8, -2, -3))\n",
     "shared", some "[-1, 2, 5, 8]", none, "", none⟩, none⟩,
  ⟨⟨"dict_keys", "out = reversed({\"z\": [], \"a\": {}, \"q\": None})\n",
     "shared", some "[\"q\", \"a\", \"z\"]", none, "", none⟩, none⟩,
  ⟨⟨"fresh_aliases", r#"a = [1]
b = [2]
src = [a, b, a]
r = reversed(src)
r.append([3])
r[0].append(9)
r[1].append(8)
out = (src, r, a, b)
"#,
     "shared", some "([[1, 9], [2, 8], [1, 9]], [[1, 9], [2, 8], [1, 9], [3]], [1, 9], [2, 8])", none, "", none⟩, none⟩,
  ⟨⟨"fresh_empty", r#"a = reversed(())
b = reversed(())
a.append(7)
out = (a, b)
"#,
     "shared", some "([7], [])", none, "", none⟩, none⟩,
  ⟨⟨"guard_nested", r#"src = [1, 2]
def work():
    for v in src:
        got = reversed(src)
        got.append(v)
        return got
r = work()
src.append(3)
out = (r, src)
"#,
     "shared", some "([2, 1, 1], [1, 2, 3])", none, "", none⟩, none⟩,
  ⟨⟨"keyword_effects", r#"events = []
def note(i, x): events.append(i); return x
out = reversed(note(1, None), note(2, 4), y=note(3, []))
"#,
     "shared", none, some "[1, 2, 3]", "reversed: unexpected keyword arguments", none⟩, some (.builtinKeyword .reversed "y")⟩,
  ⟨⟨"keyword_first", "out = reversed(None, 2, iterable=[])\n",
     "shared", none, none, "reversed: unexpected keyword arguments", none⟩, some (.builtinKeyword .reversed "iterable")⟩,
  ⟨⟨"operand_fault", r#"events = []
def note(i): events.append(i); return 1 // 0
out = reversed(note(1), x=note(2))
"#,
     "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"tuple", "out = reversed((1, 2, 3))\n",
     "shared", some "[3, 2, 1]", none, "", none⟩, none⟩,
  ⟨⟨"type_none", "out = reversed(None)\n",
     "shared", none, none, "reversed: for parameter 1: got NoneType, want iterable", none⟩, some (.builtinType .reversed (.scalar .none))⟩,
  ⟨⟨"via_alias", "out = (reversed(*[(4, 2)], **{}), reversed(range(0)))\n",
     "shared", some "([2, 4], [])", none, "", none⟩, none⟩,
  ⟨⟨"wide_boundary", "out = reversed(range(1024))[0]\n",
     "shared", some "1023", none, "", none⟩, none⟩,
  ⟨⟨"wider_range", "out = len(reversed(range(1025)))\n",
     "wider", some "1025", none, "", none⟩, some (.reversedWorkLimit 1025)⟩,
  ⟨⟨"dict_numeric_rep", r#"d = {1.0: "first", 7: "last"}
d[1] = "overwrite"
out = reversed(d)
"#,
     "shared", some "[7, 1.0]", none, "", none⟩, none⟩,
  ⟨⟨"invalid", "out = reversed(iterable=[], [1])\n", "invalid", none, none,
     "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"list_cutoff_retires", r#"src = [0] * 1025
events = []
def work():
    for v in src:
        events.append(v)
        got = reversed(src)
        return len(got)
n = work()
src.append(1)
out = (n, len(src))
"#,
     "wider", some "(1025, 1026)", some "[0]", "", none⟩, some (.reversedWorkLimit 1025)⟩,
  ⟨⟨"named_only", "out = reversed(iterable=[])\n",
     "shared", none, none, "reversed: unexpected keyword arguments", none⟩, some (.builtinKeyword .reversed "iterable")⟩,
  ⟨⟨"outer_guard_remains", r#"src = [1, 2]
events = []
def work():
    for v in src:
        got = reversed(src)
        events.append(got)
        src.append(3)
out = work()
"#,
     "shared", none, some "[[2, 1]]", "append: cannot append to list during iteration", none⟩, some (.activeIteration 4)⟩,
  ⟨⟨"range_empty", "out = reversed(range(0, 3, -1))\n",
     "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"spread_kw_fault", "out = reversed(*[[]], **{\"iterable\": []})\n",
     "shared", none, none, "reversed: unexpected keyword arguments", none⟩, some (.builtinKeyword .reversed "iterable")⟩,
  ⟨⟨"type_function", "out = reversed(len)\n",
     "shared", none, none, "reversed: for parameter 1: got builtin_function_or_method, want iterable", none⟩, some (.builtinType .reversed (.builtin .len))⟩,
  ⟨⟨"type_number", "out = reversed(3)\n",
     "shared", none, none, "reversed: for parameter 1: got int, want iterable", none⟩, some (.builtinType .reversed (.scalar (.int 3)))⟩]

def fixtures : List InlineDefinitionChecks.Fixture := controls.map Prod.fst

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (entry : InlineDefinitionChecks.Fixture × Option Lists.Error) : Bool := Id.run do
  let (fixture, expected) := entry
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller : State := ({ iterators := [91, 91] } : State).write scratch sentinel
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let expectedValue := if fixture.category == "wider" then none else fixture.result
  return decide (error = expected.map Modules.Error.runtime) && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxRecDepth 8192 in
#guard controls.all check

-- Direct layout observes exact repeated references, no input edits, mutable
-- publication from a frozen source, and the original stack including duplicates.
#guard (Id.run do
  let a : Lists.Value := .list 0
  let b : Lists.Value := .list 1
  let state : State := { heap := #[⟨.list [], false⟩, ⟨.list [], false⟩,
    ⟨.list [a, a, b], true⟩, ⟨.list (List.replicate 1025 a), false⟩], iterators := [3, 2, 3] }
  let .ok (.list 4) final := Builtins.invoke .reversed ⟨[.list 2], []⟩ state | return false
  let .error (.reversedWorkLimit 1025) cutoff := Builtins.invoke .reversed ⟨[.list 3], []⟩ state | return false
  let .error (.wrongCellKind 2) wrong := Builtins.invoke .reversed ⟨[.dict 2], []⟩ state | return false
  let .error (.danglingAddress 91) absent := Builtins.invoke .reversed ⟨[.list 91], []⟩ state | return false
  let .error (.builtinType .reversed (.set 2)) other := Builtins.invoke .reversed ⟨[.set 2], []⟩ state | return false
  return [final, cutoff, wrong, absent, other].all (fun s => s.iterators == state.iterators) &&
    decide (final.heap = state.heap.push ⟨.list [b, a, a], false⟩ ∧ cutoff.heap = state.heap ∧
      wrong.heap = state.heap ∧ absent.heap = state.heap ∧ other.heap = state.heap))

end Silmaril.Languages.Starlark.Frontend.Module.ReversedChecks
