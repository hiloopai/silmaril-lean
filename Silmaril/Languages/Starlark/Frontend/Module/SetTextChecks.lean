module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks

open Lists
open Modules (globalSlot)

def enabled : Functions.Lowering.Resolve.Profile := { set := true }

private def setup := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

def shadowSource := "set = ['雪']\nout = repr(set)\n"

private def chain := r#"
def chain(n):
    value = s
    for i in range(n):
        value = [value]
    return value
"#

def successSource := setup ++ r#"
e = set()
s = set([3, 1.0, 1, -0.0, 0, True, None, 2])
nested = [s, ('雪', s), {'key': s}]
box = [e]
def change():
    events.append(4)
    box[0] = s
    return 7
empty = str(e)
ordered = repr(s)
stock = note(1, repr)(note(2, nested))
stock_tuple = str((s,))
percent_direct = '%s' % s
percent_fields = '%s|%r' % (s, nested)
percent_named = '%(x)r' % {'x': s}
brace_fields = '{0}|{0!s}|{1!r}'.format(s, nested)
brace_named = '{x!r}'.format(x=s)
reached_brace = note(3, '{0}').format(box, change())
grown = repr(set((9,8,7,6,5,4,3,2,1,0,9,10,11,12,13,14,15,16,17)))
small = set([42])
stock_at = repr([small, 'a'*65521])
percent_below = ('a'*65526 + '%s') % small
percent_at = ('a'*65527 + '%r') % small
brace_at = ('a'*65527 + '{!r}').format(small)
"# ++ chain ++ "depth_at = repr(chain(63))\n"

private def many (n : Nat) (c : Char := 'a') : String := String.ofList (List.replicate n c)
private def short := "set([42])"
private def ordered := "set([3, 1.0, -0.0, True, None, 2])"
private def wrap (n : Nat) (text : String) := many n '[' ++ text ++ many n ']'
private def stockText (n : Nat) := "[" ++ short ++ ", \"" ++ many n ++ "\"]"

def expected : List (String × String) :=
  let nested := "[" ++ ordered ++ ", (\"雪\", " ++ ordered ++ "), {\"key\": " ++ ordered ++ "}]"
  [("empty", "set([])"), ("ordered", ordered), ("stock", nested), ("stock_tuple", "(" ++ ordered ++ ",)"),
   ("percent_direct", ordered), ("percent_fields", ordered ++ "|" ++ nested), ("percent_named", ordered),
   ("brace_fields", ordered ++ "|" ++ ordered ++ "|" ++ nested), ("brace_named", ordered),
   ("reached_brace", "[" ++ ordered ++ "]"), ("grown", "set([9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11, 12, 13, 14, 15, 16, 17])"),
   ("stock_at", stockText 65521), ("percent_below", many 65526 ++ short), ("percent_at", many 65527 ++ short),
   ("brace_at", many 65527 ++ short), ("depth_at", wrap 63 ordered)]

structure Fault where
  name : String
  source : String
  error : Error
  go : Except String String

private def makeFault (name expr : String) (error : Error) (go : Except String String) (before := "") : Fault :=
  ⟨name, setup ++ "s = set([42])\n" ++ before ++ "out = " ++ expr ++ "\nafter = note(9, 9)\n", error, go⟩

private def large := "[s, 'a'*65522]"
private def quoteSetup := "huge = 'a'*65536\nvalue = [s, huge, huge, huge, huge, huge]\n"
private def treeSetup := r#"
def tree():
    value = s
    for i in range(15):
        value = [value, value]
    return value
"#
private def treeText : Nat → String
  | 0 => short
  | n + 1 => let child := treeText n; "[" ++ child ++ ", " ++ child ++ "]"

def faults : List Fault :=
  [makeFault "stock_cap" ("note(1, repr)(note(2, " ++ large ++ "))")
     (.sequenceSizeLimit 65537) (.ok (stockText 65522)),
   makeFault "percent_cap" "note(1, 'a'*65528 + '%r') % note(2, s)"
     (.sequenceSizeLimit 65537) (.ok (many 65528 ++ short)),
   makeFault "brace_cap" "note(1, 'a'*65528 + '{!s}').format(note(2, s))"
     (.sequenceSizeLimit 65537) (.ok (many 65528 ++ short)),
   makeFault "percent_late" ("note(1, '%s%q') % note(2, (" ++ large ++ ", 0))")
     (.percentUnknown 113) (.error "unknown conversion %q"),
   makeFault "percent_surplus" ("note(1, '%r') % note(2, (" ++ large ++ ", 0))")
     .percentTooMany (.error "too many arguments for format string"),
   makeFault "brace_late" ("note(1, '{0}{missing}').format(note(2, " ++ large ++ "))")
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found"),
   makeFault "depth" "note(1, repr)(note(2, chain(64)))" .renderDepthLimit (.ok (wrap 64 short)) chain,
   makeFault "depth_before_scan" "note(1, '%r%q') % note(2, (chain(64), 0))"
     .renderDepthLimit (.error "unknown conversion %q") chain,
   makeFault "tasks" "note(1, '{!r}').format(note(2, tree()))" .renderWorkLimit (.ok (treeText 15)) treeSetup,
   makeFault "quoted_inputs" "note(1, repr)(note(2, value))" .renderWorkLimit
     (.ok ("[" ++ short ++ String.join (List.replicate 5 (", \"" ++ many 65536 ++ "\"")) ++ "]")) quoteSetup,
   makeFault "quote_after_scan" "note(1, '{0}{missing}').format(note(2, value))"
     (.formatMissingKeyword "missing".toUTF8.data.toList) (.error "format: keyword missing not found") quoteSetup]

private def eventsMatch (heap : Heap) (value : Lists.Value) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list addr => heap[addr]? == some ⟨.list (want.map (fun n => .scalar (.int n))), frozen⟩
  | _ => false

private def checkFault (item : Fault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  let .ok (.set address) := frame.bindingValue (globalSlot "s") | return false
  return error == item.error && reached.iterators == caller.iterators && eventsMatch frame.heap events false [1,2] &&
    frame.heap[address]? == some ⟨.set [.scalar (.int 42)], false⟩ &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && (frame.bindingValue (globalSlot "after")).toOption.isNone

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard ([{}, enabled] : List Functions.Lowering.Resolve.Profile).all fun profile =>
  match runUtf8 shadowSource.toUTF8 profile with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.string r#"["雪"]"#)
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published reached) =>
    (published.exports.lookup "events").any (fun v => eventsMatch reached.heap v true [1,2,3,4]) &&
      expected.all (fun (name, text) => (published.exports.lookup name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

open Functions.Builtins in
-- Host controls for recursive quoting, frozen cells, and typed reads. The
-- source constructor still only admits scalar keys.
#guard match stringRenderIn #[⟨.set [.string "\"雪", .tuple 1], true⟩,
      ⟨.tuple [.string "a"] none, false⟩] .str (.set 0),
    stringRenderIn #[] .repr (.set 0), stringRenderIn #[⟨.list [], false⟩] .repr (.set 0),
    stringRenderIn #[⟨.set [.set 0], false⟩] .repr (.set 0) with
  | .ok text, .error (.danglingAddress 0), .error (.wrongCellKind 0), .error .renderDepthLimit =>
    text == .string r#"set(["\"雪", ("a",)])"#
  | _, _, _, _ => false

open Functions.Builtins in
#guard let heap : Heap := #[⟨.set [.scalar (.int 42)], false⟩]
  match scanAggregate heap .repr 4 [.visit 1 [] (.set 0)] [],
    (scanAggregate heap .repr 5 [.visit 1 [] (.set 0)] []).bind packAggregate with
  | .error .renderWorkLimit, .ok text => text == .string short
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module.SetTextChecks
