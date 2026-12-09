module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks

open Lists Functions Modules

inductive Class where
  | shared | widerGo | checkedDomain
  deriving BEq

structure Fixture where
  name : String
  kind : Class
  source : String
  checkedOut : Option String
  goOut : Option String
  events : Option String
  goFault : Option String := none

def fixtures : List Fixture := [
  ⟨"inequality_first", .shared, r#"out = (range(5, 0, -2) != range(5, -1, -2), range(5, 0, -2) != range(5, -2, -2))
"#, some "(False, True)", some "(False, True)", none, none⟩,
  ⟨"sequences", .shared, r#"out = (range(0) == range(2, 1, 3), range(0) != range(2, 1, 3),
       range(7, 8) == range(7, 6, -9), range(7, 8) != range(8, 9),
       range(0, 3, 2) == range(0, 4, 2), range(0, 3, 2) != range(0, 4, 2),
       range(7, 0, -2) == range(7, -1, -2), range(7, 0, -2) != range(7, -2, -2),
       range(0, 6, 2) == range(0, 9, 3), range(1, 10) != range(2, 10),
       range(0, 3) == range(2, -1, -1), range(0) != range(1))
"#, (some "(True, False, True, True, True, False, True, True, False, True, False, True)"), (some "(True, False, True, True, True, False, True, True, False, True, False, True)"), none, none⟩,
  ⟨"large", .shared, r#"out = (range(1, 9223372036854775807, 2) == range(1, 9223372036854775806, 2),
       range(1, 9223372036854775807, 2) != range(1, 9223372036854775806, 2),
       range(9223372036854775807, 0, -2) == range(9223372036854775807, -1, -2))
"#, (some "(True, False, True)"), (some "(True, False, True)"), none, none⟩,
  ⟨"slices", .shared, r#"r = range(10, -20, -3)
out = (r[1:8:2] == range(7, -15, -6), r[1:8:2] != range(7, -17, -6),
       r[::-1] == range(-17, 12, 3))
"#, (some "(True, False, True)"), (some "(True, False, True)"), none, none⟩,
  ⟨"success_effects", .shared, r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = (mark(1, range(5)) == mark(2, range(0, 5, 1)),
       mark(3, range(5)) != mark(4, range(0, 6, 1)))
"#, (some "(True, True)"), (some "(True, True)"), (some "[1, 2, 3, 4]"), none⟩,
  ⟨"left_fault", .shared, r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = range(0, 3, mark(1, 0)) == mark(2, range(1))
"#, none, none, (some "[1]"), (some "range: step argument must not be zero")⟩,
  ⟨"right_fault", .shared, r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = mark(1, range(3)) != range(0, 3, mark(2, 0))
"#, none, none, (some "[1, 2]"), (some "range: step argument must not be zero")⟩,
  ⟨"order", .shared, r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = mark(1, range(0)) < mark(2, range(0))
"#, none, none, (some "[1, 2]"), (some "range < range not implemented")⟩,
  ⟨"hash", .shared, r#"out = {range(3): 0}
"#, none, none, none, (some "unhashable: range")⟩,
  ⟨"unrelated", .shared, r#"out = (1 == 1.0, [1, 2] != [1, 2], {"a": 1} == {"a": 1.0}, "x" < "y", 2 in range(4))
"#, (some "(True, False, True, True, True)"), (some "(True, False, True, True, True)"), none, none⟩,
  ⟨"mixed", .widerGo, r#"out = range(3) == [0, 1, 2]
"#, none, (some "False"), none, none⟩,
  ⟨"nested", .widerGo, r#"out = [range(3)] == [range(0, 3)]
"#, none, (some "True"), none, none⟩,
  ⟨"native_overflow", .checkedDomain, r#"r = range(-9223372036854775808, 9223372036854775807)
out = (len(r), r == range(0), r != range(0))
"#, (some "(18446744073709551615, False, True)"), none, none, (some "len: value of type range has no len")⟩,
  ⟨"beyond_int", .checkedDomain, r#"out = (range(0, 1000000000000000000000000000001, 2) == range(0, 1000000000000000000000000000002, 2),
       range(0, 1000000000000000000000000000001, 2) != range(0, 1000000000000000000000000000002, 2))
"#, (some "(True, False)"), none, none, (some "range: for parameter 2: 1000000000000000000000000000001 out of range (want value in signed 64-bit range)")⟩,
  ]

private def correctFault (name : String) (error : Lists.Error) : Bool :=
  match name, error with
  | "left_fault", .zeroRangeStep | "right_fault", .zeroRangeStep => true
  | "order", .comparisonType (.range _) (.range _) => true
  | "hash", .unhashableKey (.range _) => true
  | "mixed", .comparisonType (.range _) (.list _) => true
  | "nested", .comparisonType (.range _) (.range _) => true
  | _, _ => false

private def render (state : State) (name : String) : Option (Array UInt8) := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  rendered.stringBytes?

private def check (fixture : Fixture) : Bool := Id.run do
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let (state, ran) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, fixture.checkedOut.isSome)
    | .error (.runtime error) state => (state, fixture.checkedOut.isNone && correctFault fixture.name error)
    | .error _ state => (state, false)
  let lookup := { state with slots := (enter resolved.source caller).slots }
  return ran && state.iterators == caller.iterators &&
    render lookup "events" == fixture.events.map (·.toUTF8.data) &&
    render lookup "out" == fixture.checkedOut.map (·.toUTF8.data)

#guard fixtures.all check

-- Host-only exact heap and guard control; no cursor is acquired even on a
-- trillion-element comparison. Unrelated foreign cells are never read.
#guard (Id.run do
  let a : Lists.Value := .range ⟨0, 2000000000000, 2, by decide⟩
  let b : Lists.Value := .range ⟨0, 1999999999999, 2, by decide⟩
  let before : State := { heap := #[⟨.list [.list 99], true⟩], iterators := [0, 91] }
  let .ok (.scalar (.bool true)) eq := Comparison.apply .eq a b before | return false
  let .ok (.scalar (.bool false)) ne := Comparison.apply .ne a b before | return false
  return eq.heap == before.heap && ne.heap == before.heap &&
    eq.iterators == before.iterators && ne.iterators == before.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.RangeEqualityChecks
