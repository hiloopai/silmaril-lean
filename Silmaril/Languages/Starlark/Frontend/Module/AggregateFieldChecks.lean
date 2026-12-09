module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

public def aggregateFieldSuccess : String := setup ++ r#"
child = [0]
pair = (child, child)
def reach(tag, value):
    child[0] = note(tag, value)
    return 1.25
percent = note(1, '%s|%r|%g') % (pair, child, reach(2, -0.0))
brace = note(3, '{{{0}|{1!s}|{0!r}|{2}}}').format(pair, child, reach(4, 1e6))
raw = ''.join(['é'.elems()[0], '"', '雪'])
named_percent = '%(x)s|%(y)r|%%' % {'x': (raw,), 'y': [(), [], None]}
named_brace = '{x}|{x!s}|{x!r}'.format(x=(raw,))
raw_prefix = ''.join(['é'.elems()[0], '%s']) % ['雪']
near = ['a'*65531]
percent_below = '%r' % near
percent_at = 'x%s' % near
brace_below = '{!r}'.format(near)
brace_at = 'x{}'.format(near)

empty_dict = repr({})
d = {'z': [0], 1.0: ('old',), (raw,): {None: True}}
initial_dict = repr(d)
d[1] = -0.0
changed_dict = str(d)
removed = d.pop(1)
deleted_dict = repr(d)
d[1] = -0.0
reinserted_dict = repr(d)
aliases = [d, (d,)]
def update_live():
    d['z'][0] = 1e6
    return d
stock_reached_dict = repr([aliases, update_live()])
percent_dict = '%s|%r' % (d, {False: ['雪']})
percent_direct_dict = '%s' % d
percent_named_dict = '%(item)r' % {'item': d}
brace_dict = '{0}|{0!s}|{0!r}'.format(d)
probe = {'x': 1}
def mutate_probe(n):
    probe['x'] = n
brace_reached_dict = '{0}'.format(probe, mutate_probe(2))
percent_reached_dict = '%s|%s' % (probe, mutate_probe(3))
def grow():
    d = {}
    for i in range(11, -1, -1):
        d[i] = i
    return d
rehash_dict = repr(grow())
near_dict = {0: 'a'*65528}
dict_below = '%r' % near_dict
dict_at = 'x{!r}'.format(near_dict)
"#

private def manyA (n : Nat) : String := String.ofList (List.replicate n 'a')
private def aList (n : Nat) : String := "[\"" ++ manyA n ++ "\"]"

public def aggregateFieldValues : List (String × ByteArray) :=
  [("percent", "([-0.0], [-0.0])|[-0.0]|1.25".toUTF8),
   ("brace", "{([1e+06], [1e+06])|[1e+06]|([1e+06], [1e+06])|1.25}".toUTF8),
   ("named_percent", r#"("\xc3\"雪",)|[(), [], None]|%"#.toUTF8),
   ("named_brace", r#"("\xc3\"雪",)|("\xc3\"雪",)|("\xc3\"雪",)"#.toUTF8),
   ("raw_prefix", ⟨#[195] ++ r#"["雪"]"#.toUTF8.data⟩),
   ("percent_below", (aList 65531).toUTF8), ("percent_at", ("x" ++ aList 65531).toUTF8),
   ("brace_below", (aList 65531).toUTF8), ("brace_at", ("x" ++ aList 65531).toUTF8)] ++
  let d := r#"{"z": [1e+06], ("\xc3\"雪",): {None: True}, 1: -0.0}"#
  let near := "{0: \"" ++ manyA 65528 ++ "\"}"
  [("empty_dict", "{}"),
   ("initial_dict", r#"{"z": [0], 1.0: ("old",), ("\xc3\"雪",): {None: True}}"#),
   ("changed_dict", r#"{"z": [0], 1.0: -0.0, ("\xc3\"雪",): {None: True}}"#),
   ("deleted_dict", r#"{"z": [0], ("\xc3\"雪",): {None: True}}"#),
   ("reinserted_dict", r#"{"z": [0], ("\xc3\"雪",): {None: True}, 1: -0.0}"#),
   ("stock_reached_dict", "[[" ++ d ++ ", (" ++ d ++ ",)], " ++ d ++ "]"),
   ("percent_dict", d ++ "|{False: [\"雪\"]}"), ("percent_direct_dict", d), ("percent_named_dict", d),
   ("brace_dict", String.intercalate "|" [d, d, d]),
   ("brace_reached_dict", r#"{"x": 2}"#), ("percent_reached_dict", r#"{"x": 3}|None"#),
   ("rehash_dict", "{11: 11, 10: 10, 9: 9, 8: 8, 7: 7, 6: 6, 5: 5, 4: 4, 3: 3, 2: 2, 1: 1, 0: 0}"),
   ("dict_below", near), ("dict_at", "x" ++ near)].map fun (name, text) => (name, text.toUTF8)

private def percent (template rhs : String) (before := "") : String :=
  setup ++ before ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def brace (template args : String) (before := "") : String :=
  setup ++ before ++ "out = note(1, '" ++ template ++ "').format(*note(2, " ++ args ++ "))\n"

private def cycle := "cycle = []\ncycle.append((cycle,))\n"
private def quoteInputs := "s = 'a'*65536\nx = [s, s, s, s, s]\n"
private def hugeExpr := "['a'*65533]"
private def combined := aList 32764 ++ "(\"" ++ manyA 32764 ++ "\",)"
private def manyQuotes := "[\"" ++ String.intercalate "\", \"" (List.replicate 5 (manyA 65536)) ++ "\"]"

private def tower (n : Nat) (layer : String) : String :=
  "def tree():\n    x = 0\n    for _ in range(" ++ toString n ++ "):\n        x = " ++ layer ++ "\n    return x\n"

private def binaryText : Nat → String
  | 0 => "0"
  | n + 1 => let sub := binaryText n; "[" ++ sub ++ ", " ++ sub ++ "]"

public structure AggregateFieldFault where
  name : String
  source : String
  checked : Error → State → Bool
  go : Except String String

private def fault (name source : String) (error : Error) (go : Except String String) : AggregateFieldFault :=
  ⟨name, source, fun actual _ => actual == error, go⟩

private def cycleFault (name source : String) (go : Except String String)
    (list := true) : AggregateFieldFault :=
  ⟨name, source, fun error reached =>
    let bound := (reached.bindingValue (globalSlot "cycle")).toOption
    match error with
    | .renderListCycle address => list && bound == some (.list address)
    | .renderDictCycle address => !list && bound == some (.dict address)
    | _ => false, go⟩

private def mixedDict := "cycle = {}\na = [(cycle,)]\ncycle[0] = a\n"
private def mixedList := "cycle = []\nd = {0: (cycle,)}\ncycle.append(d)\n"
private def largeDict := "{0: 'a'*65530}"
private def largeDictText := "{0: \"" ++ manyA 65530 ++ "\"}"

private def dictTreeText : Nat → String
  | 0 => "0"
  | n + 1 => let sub := dictTreeText n; "{0: " ++ sub ++ ", 1: " ++ sub ++ "}"

private def dictionaryFaults : List AggregateFieldFault :=
  [cycleFault "dict_self" (setup ++ "cycle = {}\ncycle[0] = cycle\nout = note(1, repr)(note(2, cycle))\n")
     (.ok "{0: {...}}") false,
   cycleFault "dict_via_list" (brace "{}" "[cycle]" mixedDict) (.ok "{0: [({...},)]}") false,
   cycleFault "list_via_dict" (percent "%r" "cycle" mixedList) (.ok "[{0: ([...],)}]"),
   cycleFault "dict_late_cycle" (brace "{}{}" ("[" ++ largeDict ++ ", cycle]") mixedDict)
     (.ok (largeDictText ++ "{0: [({...},)]}")) false,
   fault "dict_over" (percent "%s" largeDict) (.sequenceSizeLimit 65537) (.ok largeDictText),
   fault "dict_percent_late" (percent "%s%q" ("(" ++ largeDict ++ ", 0)"))
     (.percentUnknown 113) (.error "unknown conversion %q"),
   fault "dict_brace_late" (brace "{0}{missing}" ("[" ++ largeDict ++ "]"))
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found"),
   fault "dict_depth" (percent "%s" "tree()" (tower 65 "{0: x}")) .renderDepthLimit
     (.ok (String.join (List.replicate 65 "{0: ") ++ "0" ++ String.join (List.replicate 65 "}"))),
   fault "dict_work" (brace "{!r}" "[tree()]" (tower 15 "{0: x, 1: x}")) .renderWorkLimit
     (.ok (dictTreeText 15)),
   fault "dict_quote_keys_values" (percent "%s" "[d, d, d]" "s = 'a'*65536\nd = {s: s}\n")
     .renderWorkLimit (.ok (let q := "\"" ++ manyA 65536 ++ "\""
                           "[" ++ String.intercalate ", " (List.replicate 3 ("{" ++ q ++ ": " ++ q ++ "}")) ++ "]")),
   ⟨"dict_key_before_value", brace "{!s}" "[{(bad,): cycle}]" (mixedDict ++ "def bad():\n    pass\n"),
     (fun error reached => match error with
      | .formatValue value false => (reached.bindingValue (globalSlot "bad")).toOption == some value
      | _ => false), .ok "{(<function bad>,): {0: [({...},)]}}"⟩,
   ⟨"dict_entry_order", percent "%r" "{'z': bad, 'a': cycle}" (mixedDict ++ "bad = range(3)\n"),
     (fun error reached => match error with
      | .formatValue value true => (reached.bindingValue (globalSlot "bad")).toOption == some value
      | _ => false), .ok r#"{"z": range(3), "a": {0: [({...},)]}}"#⟩]

/-- The Go result is an independent expected byte string or an exact diagnostic.
A successful Go result paired with a Lean fault is a checked-profile difference. -/
public def aggregateFieldFaults : List AggregateFieldFault :=
  [fault "percent_above" (percent "%s%s" "(['a'*32764], ('a'*32764,))") (.sequenceSizeLimit 65537) (.ok combined),
   fault "brace_above" (brace "{}{!r}" "[['a'*32764], ('a'*32764,)]") (.sequenceSizeLimit 65537) (.ok combined),
   fault "percent_late" (percent "%s%q" ("(" ++ hugeExpr ++ ", 0)")) (.percentUnknown 113) (.error "unknown conversion %q"),
   fault "brace_late" (brace "{!s}{missing}" ("[" ++ hugeExpr ++ "]"))
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found"),
   fault "percent_surplus" (percent "%s" ("(" ++ hugeExpr ++ ", 0)"))
     .percentTooMany (.error "too many arguments for format string"),
   fault "percent_quote_late" (percent "%r%q" "(x, 0)" quoteInputs) (.percentUnknown 113) (.error "unknown conversion %q"),
   fault "brace_quote_late" (brace "{0!r}{missing}" "[x]" quoteInputs)
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found"),
   fault "percent_quote_work" (percent "%r" "x" quoteInputs) .renderWorkLimit (.ok manyQuotes),
   fault "brace_shared_quote_work" (brace "{0}{0}{0}{0}{0}" "[[s]]" quoteInputs) .renderWorkLimit
     (.ok (String.join (List.replicate 5 (aList 65536)))),
   fault "brace_shared_quote_late" (brace "{0}{0}{0}{0}{0}{missing}" "[[s]]" quoteInputs)
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found"),
   fault "percent_depth" (percent "%r" "tree()" (tower 65 "[x]")) .renderDepthLimit
     (.ok (String.ofList (List.replicate 65 '[') ++ "0" ++ String.ofList (List.replicate 65 ']'))),
   fault "brace_tasks" (brace "{!r}" "[tree()]" (tower 16 "[x, x]")) .renderWorkLimit (.ok (binaryText 16)),
   cycleFault "percent_late_cycle" (percent "%s%r" ("(" ++ hugeExpr ++ ", cycle)") cycle)
     (.ok (aList 65533 ++ "[([...],)]")),
   cycleFault "brace_late_cycle" (brace "{}{!s}" ("[" ++ hugeExpr ++ ", cycle]") cycle)
     (.ok (aList 65533 ++ "[([...],)]")),
   cycleFault "percent_early_cycle" (percent "%r%q" "(cycle, 0)" cycle) (.error "unknown conversion %q"),
   cycleFault "brace_early_cycle" (brace "{!r}{missing}" "[cycle]" cycle) (.error "format: keyword missing not found"),
   fault "brace_spec_before_cycle" (brace "{!s:4}" "[cycle]" cycle)
     (.formatSpec [52]) (.error "format spec features not supported in replacement fields: 4"),
   fault "percent_key_before_cycle" (percent "%(missing)r" "{'x': cycle}" cycle)
     (.percentMissingKey "missing".toUTF8.data.toList) (.error "key not found: missing"),
   ⟨"percent_leaf", percent "%s" "[bad, cycle]" (cycle ++ "bad = range(3)\n"), (fun error reached =>
      match error with
      | .formatValue value false => (reached.bindingValue (globalSlot "bad")).toOption == some value
      | _ => false), .ok "[range(3), [([...],)]]"⟩] ++ dictionaryFaults

private def effects (value : Lists.Value) (heap : Heap) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list address =>
    match heap[address]? with
    | some ⟨.list actual, isFrozen⟩ => isFrozen == frozen && actual == want.map (fun n => .scalar (.int n))
    | _ => false
  | _ => false

private def checkFault (item : AggregateFieldFault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  return reached.iterators == caller.iterators && effects events frame.heap false [1, 2] &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && item.checked error frame

#guard aggregateFieldFaults.all checkFault

#guard match runUtf8 aggregateFieldSuccess.toUTF8 with
  | .ok (.ok published state) =>
    (published.exports.lookup "events").any (fun value => effects value state.heap true [1, 2, 3, 4]) &&
      state.iterators.isEmpty && aggregateFieldValues.all (fun (name, bytes) =>
        (published.exports.lookup name |>.bind Lists.Value.stringBytes?) == some bytes.data)
  | _ => false

-- Malformed host references remain cell faults, even if the address is on
-- the active path under the other container kind.
open Functions.Builtins in
#guard match stringRenderIn #[] .repr (.dict 0),
    stringRenderIn #[⟨.list [.dict 0], false⟩] .str (.list 0) with
  | .error (.danglingAddress 0), .error (.wrongCellKind 0) => true
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
