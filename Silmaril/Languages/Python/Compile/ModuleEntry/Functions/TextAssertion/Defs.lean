module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecimalLiteral.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextSlice.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListSlice.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Checked stock text assertions and direct partition calls -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextAssertion

open Source (Expr Scope Stmt)


abbrev Input := Core.Closure.Executor.Operand ⟨0, 0, 0⟩

def partitionDirection? : String → Option Bool
  | "partition" => some false
  | "rpartition" => some true
  | _ => none

def equalityNegated? : Source.Comparison → Option Bool
  | .eq => some false
  | .ne => some true
  | _ => none

def isOr : Source.BooleanOperator → Bool
  | .and_ => false
  | .or_ => true

def hasDefinition (scope : Scope) (name : String) : Bool :=
  scope.occurrences.any fun use => use.occurrence.name == name && use.occurrence.use == .definition

def classTestArgument? (scope : Scope) : Expr →
    Option (Core.Closure.Executor.PreparedArgument ⟨0, 0, 0⟩)
  | .name name => (globalReference? scope name).map fun _ => .name (.global name)
  | .call (.name name) [] | .callWith (.name name) [] =>
    if hasDefinition scope name then none
    else (globalReference? scope name).map fun _ => .nullaryCall (.global name)
  | source => (Dictionary.atom? source).map .atom

def classInfoLeaves? (scope : Scope) : Nat → Expr →
    Option (List (Core.Closure.Executor.PreparedArgument ⟨0, 0, 0⟩))
  | 0, _ => none
  | depth + 1, .tuple items => (items.mapM (classInfoLeaves? scope depth)).map List.flatten
  | _ + 1, source => (classTestArgument? scope source).map fun argument => [argument]

/-- Classinfo tuple displays are observed only by the two exact probes.
Preserve their ordered argument preparation and bound the nesting depth. -/
def stockClassTest? (scope : Scope) : Expr → Option Input
  | .call (.name name) [subject, classInfo]
  | .callWith (.name name) [(.positional, subject), (.positional, classInfo)] => do
    unless name == "isinstance" || name == "issubclass" do none
    if hasDefinition scope name then none else do
      let _ ← globalReference? scope name
      let first ← classTestArgument? scope subject
      let leaves ← classInfoLeaves? scope 17 classInfo
      return .classTest (.global name) first leaves
  | _ => none

def rsplitLiteral? (points : List UInt32) (arguments : List Expr) : Option Core.Text.Rsplit.Plan := do
  let (separator, limit) ← match arguments with
    | [.text separator] => some (separator, -1)
    | [.text separator, count] => (integerLiteral? count).map fun limit => (separator, limit)
    | _ => none
  Core.Text.Rsplit.check? (← Core.Text.ofPoints? points) (← Core.Text.ofPoints? separator) limit

/-- Positional literal calls on an exact string. Omitted or `None` separators
have different whitespace semantics and are not admitted here. -/
def rsplitPlan? : Expr → Option Core.Text.Rsplit.Plan
  | .call (.attribute (.text points) "rsplit") arguments => rsplitLiteral? points arguments
  | .callWith (.attribute (.text points) "rsplit") arguments => do
    let positional ← arguments.mapM fun
      | (.positional, source) => some source
      | _ => none
    rsplitLiteral? points positional
  | _ => none

def exactBytes? : Expr → Option Core.Bytes.Expr
  | .bytes contents => some (.literal contents)
  | .binary .add left right => return .concat (← exactBytes? left) (← exactBytes? right)
  | _ => none

def bytesOperator? : Source.Comparison → Option Core.Bytes.Comparison
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

def bytesLink? (link : Source.Comparison × Expr) : Option (Core.Bytes.Comparison × Core.Bytes.Expr) :=
  return (← bytesOperator? link.1, ← exactBytes? link.2)

def bytesTest? (left : Expr) (links : List (Source.Comparison × Expr)) : Option Core.Bytes.Test := do
  let first ← exactBytes? left
  let (head :: tail) := links | none
  let (op, second) ← bytesLink? head
  return ⟨first, op, second, ← tail.mapM bytesLink?⟩

inductive Expression (scope : Scope) : Expr → Input → Prop where
  | bytes {source expression} (checked : exactBytes? source = some expression) :
      Expression scope source (.exactBytes expression)
  | bytesTest {left links test} (checked : bytesTest? left links = some test) :
      Expression scope (.comparison left links) (.exactBytesTest test)
  | literal {source value} (checked : Dictionary.atom? source = some value) :
      Expression scope source (.literal (Core.Closure.Value.ofTupleElement value))
  | finiteFloat {source value} (checked : DecimalCallLiteral source value) :
      Expression scope source (.literal (.float64 value))
  | global {name} (reference : GlobalReference scope name) :
      Expression scope (.name name) (.readGlobal name)
  | tuple {elements items} (checked : elements.mapM Dictionary.atom? = some items) :
      Expression scope (.tuple elements) (.literal (.tuple items))
  | list {elements items} (checked : elements.mapM Dictionary.atom? = some items) :
      Expression scope (.list_ elements) (.flatListDisplay (items.map .literal))
  | index {points source text offset} (receiver : Core.Text.ofPoints? points = some text)
      (checked : integerLiteral? source = some offset) :
      Expression scope (.subscript (.text points) source) (.textIndex text offset)
  | slice {points start stop step text bounds} (receiver : Core.Text.ofPoints? points = some text)
      (checked : TextSlice.bounds? start stop step = some bounds) :
      Expression scope (.slice (.text points) start stop step) (.textSlice text bounds)
  | partition {source points field argument text reverse operand}
      (site : source = .call (.attribute (.text points) field) [argument] ∨
        source = .callWith (.attribute (.text points) field) [(.positional, argument)])
      (receiver : Core.Text.ofPoints? points = some text)
      (method : partitionDirection? field = some reverse)
      (prepared : Expression scope argument operand) :
      Expression scope source (.textPartition reverse text operand)
  | rsplit {source plan} (checked : rsplitPlan? source = some plan) :
      Expression scope source (.textRsplit plan)
  | classTest {source operand} (checked : stockClassTest? scope source = some operand) :
      Expression scope source operand
  | equality {left right op negated lhs rhs} (operator : equalityNegated? op = some negated)
      (first : Expression scope left lhs) (second : Expression scope right rhs) :
      Expression scope (.comparison left [(op, right)]) (.stockEquality negated lhs rhs)
  | not {source operand} (checked : Expression scope source operand) :
      Expression scope (.unary .not_ source) (.checkedTruth true operand)
  | shortCircuit {op left right lhs rhs}
      (first : Expression scope left lhs) (second : Expression scope right rhs) :
      Expression scope (.booleanOp op [left, right]) (.shortCircuit (isOr op) lhs rhs)

def lowerPartition (scope : Scope) (source : Expr) (points : List UInt32) (field : String)
    (argument : Expr) (site : source = .call (.attribute (.text points) field) [argument] ∨
      source = .callWith (.attribute (.text points) field) [(.positional, argument)])
    (prepared : {operand // Expression scope argument operand}) :
    Option {operand // Expression scope source operand} :=
  match receiver : Core.Text.ofPoints? points, method : partitionDirection? field with
  | some text, some reverse =>
    some ⟨.textPartition reverse text prepared.val, .partition site receiver method prepared.property⟩
  | _, _ => none

def lower (scope : Scope) : (source : Expr) → Option {operand // Expression scope source operand}
  | .name name =>
    (globalReference? scope name).map fun reference => ⟨.readGlobal name, .global reference⟩
  | .tuple elements =>
    match checked : elements.mapM Dictionary.atom? with
    | some items => some ⟨.literal (.tuple items), .tuple checked⟩
    | none => none
  | .list_ elements =>
    match checked : elements.mapM Dictionary.atom? with
    | some items => some ⟨.flatListDisplay (items.map .literal), .list checked⟩
    | none => none
  | .subscript (.text points) index =>
    match receiver : Core.Text.ofPoints? points, checked : integerLiteral? index with
    | some text, some offset => some ⟨.textIndex text offset, .index receiver checked⟩
    | _, _ => none
  | .slice (.text points) start stop step =>
    match receiver : Core.Text.ofPoints? points, checked : TextSlice.bounds? start stop step with
    | some text, some bounds => some ⟨.textSlice text bounds, .slice receiver checked⟩
    | _, _ => none
  | .call (.attribute (.text points) field) [argument] => do
    let prepared ← lower scope argument
    lowerPartition scope _ points field argument (.inl rfl) prepared
  | .callWith (.attribute (.text points) field) [(.positional, argument)] => do
    let prepared ← lower scope argument
    lowerPartition scope _ points field argument (.inr rfl) prepared
  | .comparison left [(op, right)] =>
    match checked : bytesTest? left [(op, right)] with
    | some plan => some ⟨.exactBytesTest plan, .bytesTest checked⟩
    | none => do
      match operator : equalityNegated? op with
      | none => none
      | some negated =>
        let first ← lower scope left
        let second ← lower scope right
        return ⟨.stockEquality negated first.val second.val, .equality operator first.property second.property⟩
  | .comparison left links =>
    match checked : bytesTest? left links with
    | some plan => some ⟨.exactBytesTest plan, .bytesTest checked⟩
    | none => none
  | .unary .not_ value => do
    let checked ← lower scope value
    return ⟨.checkedTruth true checked.val, .not checked.property⟩
  | .booleanOp op [left, right] => do
    let first ← lower scope left
    let second ← lower scope right
    return ⟨.shortCircuit (isOr op) first.val second.val, .shortCircuit first.property second.property⟩
  | source =>
    match checked : Dictionary.atom? source with
    | some value => some ⟨.literal (Core.Closure.Value.ofTupleElement value), .literal checked⟩
    | none =>
      if let some rounded := lowerDecimalCallLiteral? source then
        some ⟨.literal (.float64 rounded.val), .finiteFloat rounded.property⟩
      else
        match checked : stockClassTest? scope source with
        | some operand => some ⟨operand, .classTest checked⟩
        | none => none

/-- Restrict the new chain to equality terms in the existing stock operand
profile. List equality returns a Boolean here; it does not itself assert. -/
inductive EqualityTerm (scope : Scope) : Expr → Input → Prop where
  | eq {left right lhs rhs} (first : Expression scope left lhs) (second : Expression scope right rhs) :
      EqualityTerm scope (.comparison left [(.eq, right)]) (.stockEquality false lhs rhs)

def equalityTerm? (scope : Scope) : (source : Expr) → Option {test // EqualityTerm scope source test}
  | .comparison left [(.eq, right)] => do
    let lhs ← lower scope left
    let rhs ← lower scope right
    return ⟨.stockEquality false lhs.val rhs.val, .eq lhs.property rhs.property⟩
  | _ => none

inductive AndTests (scope : Scope) : List Expr → Input → Prop where
  | last {source test} (checked : EqualityTerm scope source test) : AndTests scope [source] test
  | next {source rest test tail} (checked : EqualityTerm scope source test) (remaining : AndTests scope rest tail) :
      AndTests scope (source :: rest) (.shortCircuit false test tail)

def andTests? (scope : Scope) : (terms : List Expr) → Option {test // AndTests scope terms test}
  | [] => none
  | [source] => (equalityTerm? scope source).map fun test => ⟨test.val, .last test.property⟩
  | first :: second :: rest => do
    let test ← equalityTerm? scope first
    let tail ← andTests? scope (second :: rest)
    return ⟨.shortCircuit false test.val tail.val, .next test.property tail.property⟩

/-- Both members are evaluated on the failure path. A name may refer to a
list made by another instruction; a display constructs a fresh list. -/
inductive ListMember (scope : Scope) : Expr → Input → Prop where
  | name {name} (reference : GlobalReference scope name) : ListMember scope (.name name) (.readGlobal name)
  | display {items values} (checked : items.mapM Dictionary.atom? = some values) (bounded : items.length ≤ 12) :
      ListMember scope (.list_ items) (.flatListDisplay (values.map .literal))

def listMember? (scope : Scope) : (source : Expr) → Option {operand // ListMember scope source operand}
  | .name name => (globalReference? scope name).map fun reference => ⟨.readGlobal name, .name reference⟩
  | .list_ items =>
    if bounded : items.length ≤ 12 then
      match checked : items.mapM Dictionary.atom? with
      | some values => some ⟨.flatListDisplay (values.map .literal), .display checked bounded⟩
      | none => none
    else none
  | _ => none

inductive Plan where
  | assertion (test : Input) (message : Option Input)
  | discard (call : Input)

def isPartition : Input → Bool
  | .textPartition .. => true
  | _ => false

inductive Translation (scope : Scope) : Stmt → Plan → Prop where
  | assertion {source test} (condition : Expression scope source test) :
      Translation scope (.assert_ source none) (.assertion test none)
  | message {source text test value} (condition : Expression scope source test)
      (message : Expression scope text value) :
      Translation scope (.assert_ source (some text)) (.assertion test (some value))
  | listTupleMessage {terms left right test lhs rhs} (bounds : 2 ≤ terms.length ∧ terms.length ≤ 8)
      (condition : AndTests scope terms test) (first : ListMember scope left lhs) (second : ListMember scope right rhs) :
      Translation scope (.assert_ (.booleanOp .and_ terms) (some (.tuple [left, right])))
        (.assertion test (some (.listPairTuple lhs rhs)))
  | listSliceChain {source plan} (checked : ListSlice.Translation scope source plan) :
      Translation scope (.assert_ source none) (.assertion (.flatListSliceChain plan) none)
  | rsplitDiscard {source plan} (checked : rsplitPlan? source = some plan) :
      Translation scope (.expression source) (.discard (.textRsplit plan))
  | partitionDiscard {source call} (checked : Expression scope source call)
      (method : isPartition call = true) : Translation scope (.expression source) (.discard call)

/-- A fresh split result compared with a bounded list display, optionally
with its own separate split as the assertion message. Both calls remain
operands, so the existing assertion step controls when they execute. -/
def rsplitAssertion? (scope : Scope) : (statement : Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.comparison left [(.eq, .list_ items)]) message => do
    match lhs : rsplitPlan? left with
    | none => none
    | some plan => do
      unless items.length ≤ 129 do none
      let rhs ← lower scope (.list_ items)
      let test : Input := .stockEquality false (.textRsplit plan) rhs.val
      have comparison : Expression scope (.comparison left [(.eq, .list_ items)]) test :=
        .equality rfl (.rsplit lhs) rhs.property
      match messageEq : message with
      | none => return ⟨.assertion test none, messageEq.symm ▸ .assertion comparison⟩
      | some source =>
        match payload : rsplitPlan? source with
        | none => none
        | some msg => some ⟨.assertion test (some (.textRsplit msg)),
          messageEq.symm ▸ .message comparison (.rsplit payload)⟩
  | .expression source =>
    match checked : rsplitPlan? source with
    | none => none
    | some plan => some ⟨.discard (.textRsplit plan), .rsplitDiscard checked⟩
  | _ => none

def listSliceAssertion? (scope : Scope) : (statement : Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ source none => do
    let checked ← ListSlice.check? scope source
    return ⟨.assertion (.flatListSliceChain checked.val) none, .listSliceChain checked.property⟩
  | _ => none

def listTupleMessage? (scope : Scope) : (statement : Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ (.booleanOp .and_ terms) (some (.tuple [left, right])) => do
    if bounds : 2 ≤ terms.length ∧ terms.length ≤ 8 then
      let test ← andTests? scope terms
      let lhs ← listMember? scope left
      let rhs ← listMember? scope right
      return ⟨.assertion test.val (some (.listPairTuple lhs.val rhs.val)),
        .listTupleMessage bounds test.property lhs.property rhs.property⟩
    else none
  | _ => none

def check (scope : Scope) : (statement : Stmt) → Option {plan // Translation scope statement plan}
  | .assert_ source none => do
    let test ← lower scope source
    return ⟨.assertion test.val none, .assertion test.property⟩
  | .assert_ source (some message) => do
    let test ← lower scope source
    match bytes : exactBytes? message with
    | some expression =>
      some ⟨.assertion test.val (some (.exactBytes expression)), .message test.property (.bytes bytes)⟩
    | none => do
      let value ← lower scope message
      return ⟨.assertion test.val (some value.val), .message test.property value.property⟩
  | .expression source => do
    let call ← lower scope source
    if method : isPartition call.val then return ⟨.discard call.val, .partitionDiscard call.property method⟩
    else none
  | _ => none

/-- The stock truth projection checks the reached value before the ordinary
assertion rule decides whether to evaluate its message. -/
def checkedTruth (value : Input) : Input := .checkedTruth false value

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextAssertion
