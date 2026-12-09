module

public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Range.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Agreement
import Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Ordering
import Init.Data.String.Lemmas.Pattern.Find.String

public section

namespace Silmaril.Languages.Starlark.Lists.Comparison

/-- A successfully equal prefix of paired fields can be dropped before ordering. -/
theorem lexicographic_equal_prefix {α : Type} (op : OrderOp)
    (equal order : α → α → Except Error Bool) (xs ys leftTail rightTail : List α)
    (lengths : xs.length = ys.length)
    (prefixEqual : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true) :
    lexicographic op equal order (xs ++ leftTail) (ys ++ rightTail) =
      lexicographic op equal order leftTail rightTail :=
  Proofs.Languages.Starlark.Lists.Comparison.lexicographic_equal_prefix
    op equal order xs ys leftTail rightTail lengths prefixEqual

/-- The first unequal pair is ordered without consulting either remaining tail. -/
theorem lexicographic_first_difference {α : Type} (op : OrderOp)
    (equal order : α → α → Except Error Bool) (xs ys leftTail rightTail : List α) (x y : α)
    (lengths : xs.length = ys.length)
    (prefixEqual : ∀ pair ∈ xs.zip ys, equal pair.1 pair.2 = .ok true)
    (different : equal x y = .ok false) :
    lexicographic op equal order (xs ++ x :: leftTail) (ys ++ y :: rightTail) = order x y := by
  rw [lexicographic_equal_prefix op equal order xs ys _ _ lengths prefixEqual]
  simp [lexicographic, different]

/-- Membership recognizes a contiguous substring in the valid-string profile. -/
theorem byteStringContains_true_iff (bytes fragment : Array UInt8) (value : Value)
    (read : value.stringBytes? = some fragment) :
    byteStringContains bytes value = .ok true ↔ fragment.toList <:+: bytes.toList := by
  simp [byteStringContains, read]

theorem stringContains_true_iff (needle text : String) :
    stringContains text (.string needle) = .ok true ↔ needle.toList <:+: text.toList := by
  simp [stringContains]

/-- Transfer ordered scans from a relational test to its exact result function. -/
theorem scans_iff_scan {α : Type} {tests : α → Except Error Bool → Prop}
    {test : α → Except Error Bool} (agrees : ∀ item out, tests item out ↔ test item = out)
    (decisive : Bool) (items : List α) (out : Except Error Bool) :
    Scans tests decisive items out ↔ scan test decisive items = out :=
  Proofs.Languages.Starlark.Lists.Comparison.scans_iff_scan agrees decisive items out

theorem looksUp_iff_findEntry (key : Key) (entries : List Entry) (out : Option Entry) :
    LooksUp key entries out ↔ findEntry key entries = out :=
  Proofs.Languages.Starlark.Lists.Comparison.looksUp_iff_findEntry key entries out

theorem dictionaryLookup_iff (heap : Heap) (address : Address) (key : Value)
    (out : Except Error (Option Entry)) :
    DictionaryLookup heap address key out ↔ lookupDictionary heap address key = out :=
  Proofs.Languages.Starlark.Lists.Comparison.dictionaryLookup_iff heap address key out

theorem probes_iff_probe {α : Type} {tests : α → Except Error Bool → Prop}
    {test : α → Except Error Bool} (agree : ∀ item out, tests item out ↔ test item = out)
    (candidates : List α) (out : Except Error (Option α)) :
    Probes tests candidates out ↔ probe test candidates = out :=
  Proofs.Languages.Starlark.Lists.Comparison.probes_iff_probe agree candidates out

/-- A total canonical code test specializes the ordered probe to normal lookup. -/
theorem probe_cached (key : Key) (entries : List Entry) :
    probe (fun entry : Entry => .ok (entry.keyCode == key)) entries = .ok (findEntry key entries) :=
  Proofs.Languages.Starlark.Lists.Comparison.probe_cached key entries

theorem lookupOrMiss_some_iff {α : Type} (out : Except Error (Option α)) (value : α) :
    lookupOrMiss out = some value ↔ out = .ok (some value) := by
  cases out <;> simp [lookupOrMiss]

/-- In a valid table, a key selects its entry regardless of insertion position. -/
theorem findEntry_some_iff_of_unique (key : Key) (entries : List Entry) (entry : Entry)
    (unique : UniqueKeyCodes entries) :
    findEntry key entries = some entry ↔ entry ∈ entries ∧ entry.keyCode = key :=
  Proofs.Languages.Starlark.Lists.Comparison.findEntry_some_iff_of_unique key entries entry unique

/-- The dictionary display's checked append preserves unique key codes. -/
theorem uniqueKeyCodes_append_of_missing (entry : Entry) (entries : List Entry)
    (unique : UniqueKeyCodes entries) (missing : findEntry entry.keyCode entries = none) :
    UniqueKeyCodes (entries ++ [entry]) :=
  Proofs.Languages.Starlark.Lists.Comparison.uniqueKeyCodes_append_of_missing entry entries unique missing

/-- Dictionary assignment preserves unique key codes on both replacement and insertion. -/
theorem uniqueKeyCodes_putEntry (entry : Entry) (entries : List Entry)
    (unique : UniqueKeyCodes entries) : UniqueKeyCodes (putEntry entry entries) :=
  Proofs.Languages.Starlark.Lists.Comparison.uniqueKeyCodes_putEntry entry entries unique

theorem equalAt_iff (heap : Heap) (depth : Nat) (left right : Value)
    (out : Except Error Bool) :
    EqualAt heap depth left right out ↔ equalAt heap depth left right = out :=
  Proofs.Languages.Starlark.Lists.Comparison.equalAt_iff heap depth left right out

/-- Agreement for bounded key equality on an already selected candidate order. -/
theorem probesKeys_iff (heap : Heap) (depth : Nat) (key : Value) (candidates : List Entry)
    (out : Except Error (Option Entry)) :
    Probes (fun entry => EqualAt heap depth key entry.key) candidates out ↔
      probeKeys heap depth key candidates = out :=
  probes_iff_probe (fun entry => equalAt_iff heap depth key entry.key) candidates out

theorem containsAt_iff (heap : Heap) (depth : Nat) (needle target : Value)
    (out : Except Error Bool) :
    ContainsAt heap depth needle target out ↔ containsAt heap depth needle target = out :=
  Proofs.Languages.Starlark.Lists.Comparison.containsAt_iff heap depth needle target out

/-- On either operator, the entire reached state is returned unchanged.
Only a successful result is negated by `not in`. -/
theorem apply_setMembership (state : State) (key : Value) (address : Address) (out : Except Error Bool)
    (ran : GoSet.Snapshot.Contains state.heap address key out) :
    apply .mem key (.set address) state = finish out state ∧
    apply .notMem key (.set address) state = finish (out.map (! ·)) state := by
  have contains := (containsAt_iff state.heap defaultDepth key (.set address) out).mp (.set rfl ran)
  constructor <;> rw [apply, evaluate, contains] <;> rfl

/-- Both bytes operators use the same independent needle judgment at the
reached state. Only a Boolean result is negated; the error and the entire
state are identical, including the frame and all enclosing iterator guards. -/
theorem apply_bytesMembership (state : State) (needle : Value) (target : Array UInt8)
    (out : Except Error Bool) (ran : BinaryMembership.Contains target needle out) :
    apply .mem needle (.bytes target) state = finish out state ∧
    apply .notMem needle (.bytes target) state = finish (out.map (! ·)) state := by
  have contains := (containsAt_iff state.heap defaultDepth needle (.bytes target) out).mp (.bytes rfl ran)
  constructor <;> rw [apply, evaluate, contains] <;> rfl

/-- Bounded heap ordering agrees with the independent prefix traversal rules. -/
theorem orderedAt_iff (heap : Heap) (op : OrderOp) (depth : Nat) (left right : Value)
    (out : Except Error Bool) :
    OrderedAt heap op depth left right out ↔ orderedAt heap op depth left right = out :=
  Proofs.Languages.Starlark.Lists.Comparison.orderedAt_iff heap op depth left right out

theorem orderedOperands_iff (heap : Heap) (op : OrderOp) (left right : Value) (out : Except Error Bool) :
    OrderedOperands heap op left right out ↔ orderedOperands heap op left right = out :=
  Proofs.Languages.Starlark.Lists.Comparison.orderedOperands_iff heap op left right out

/-- Once both operands have run, binary order changes no part of the reached state. -/
theorem apply_bytesOrder (op : OrderOp) (left right : Array UInt8) (state : State) (order : Ordering)
    (ran : BinaryOrder.Compares left.toList right.toList order) :
    apply (.ordered op) (.bytes left) (.bytes right) state = .ok (.scalar (.bool (op.test order))) state :=
  congrArg (fun out => finish out state) ((orderedOperands_iff state.heap op _ _ _).mp (.binary ran))

theorem binaryEquals_iff (left right : Value) (flag : Bool) :
    BinaryEquals left right flag ↔ binaryEquality? left right = some flag :=
  Proofs.Languages.Starlark.Lists.Comparison.binaryEquals_iff left right flag

theorem equalOperands_iff (heap : Heap) (left right : Value) (out : Except Error Bool) :
    EqualOperands heap left right out ↔ equalOperands heap left right = out :=
  Proofs.Languages.Starlark.Lists.Comparison.equalOperands_iff heap left right out

/-- Once both operands have run, direct range equality returns a Boolean
without changing any part of the reached state. -/
theorem apply_rangeEq (left right : RangeValue) (state : State) :
    apply .eq (.range left) (.range right) state = .ok (.scalar (.bool (left.sequenceEquals right))) state := rfl

/-- Direct range inequality complements the same test, also without effects. -/
theorem apply_rangeNe (left right : RangeValue) (state : State) :
    apply .ne (.range left) (.range right) state = .ok (.scalar (.bool (!left.sequenceEquals right))) state := rfl

theorem tests_iff_evaluate (heap : Heap) (left right : Value) (op : ComparisonOp)
    (out : Except Error Bool) :
    Tests heap left right op out ↔ evaluate heap op left right = out :=
  Proofs.Languages.Starlark.Lists.Comparison.tests_iff_evaluate heap left right op out

end Silmaril.Languages.Starlark.Lists.Comparison
