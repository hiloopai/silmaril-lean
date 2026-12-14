module

public import Silmaril.Languages.Python.Compile.Closure.Thms
public import Silmaril.Languages.Python.Core.Closure.Try.Finally.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Dictionary.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecimalLiteral.Defs

/-! # Source closure bodies awaiting code linking

The fixed positional profile lowers nested declarations, name reads and
writes, integer addition, integer multiplication and calls. A child declaration retains its
analyzed path, distinct parameter destinations and ordered capture
operands so a code linker can choose the numeric key.
-/

namespace Silmaril.Languages.Python.Compile.Closure.Body

open Source (BlockPath Name Scope ScopeTree)
open Core.Closure

@[expose] public section

inductive GlobalRead (scope : Scope) (name : Name) : Prop where
  | implicit (access : scope.access name = some .implicitGlobal)
  | declared (access : scope.access name = some .declaredGlobal)

inductive Expr (layout : Core.Closure.Layout) where
  /-- Synthesized at the end of an ordinary function body. -/
  | none
  | integer (value : Int)
  | float64 (value : Silmaril.Numeric.Ieee754.F64.Finite)
  | text (value : Core.Text)
  /-- A literal Boolean test in a message-free body assertion. -/
  | boolean (value : Bool)
  | read (slot : Slot layout)
  | globalName (name : Name)
  | readStockClass (receiver : Expr layout)
  | classIs (receiver expected : Expr layout)
  | classValueIs (left right : Expr layout)
  | isNone (value : Expr layout)
  | instanceDictionary (receiver : Expr layout)
  | readAttribute (receiver : Expr layout) (field : Name)
  | explicitTypeNew (receiver subtype name bases namespaceArg : Expr layout)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | stockObjectNe (left right : Expr layout)
  /-- Equality against an integer literal in a message-free assertion. -/
  | eqInt (left : Expr layout) (right : Int)
  | greaterInt (value : TupleItem layout) (threshold : Int)
  | preparedNext (callee input : TupleItem layout)
  | eqText (left : Expr layout) (right : Core.Text)
  | eqTuple (left : Expr layout) (right : List (TupleItem layout))
  | eqDictionary (left : Expr layout) (right : List Core.Module.Dictionary.Entry)
  | eqNames (left right : Expr layout)
  | eqItemInt (receiver : Expr layout) (key : Core.Text) (right : Int)
  | tupleIndex (receiver index : TupleItem layout)
  | eqTupleIndexInt (receiver index : TupleItem layout) (right : Int)
  | eqTupleLen (callee actual : Expr layout) (right : Int)
  | dictLacks (key : Core.Text) (receiver : Expr layout)
  | add (left right : Expr layout)
  | mul (left right : Expr layout)
  | capturedCallInt (operator : IntegerAugment) (first : Fin layout.captures)
      (right : Sum Int (Fin layout.captures))
  | augmentName (op : IntegerAugment) (left right : TupleItem layout)
  | tuple (items : List (TupleItem layout))
  /-- A checked return display whose result retains its fresh heap identity. -/
  | freshTuple (items : List (TupleItem layout))
  | dictionaryTuple (members : List (Slot layout))
  | assertionTuple (items : List (TupleItem layout))
  | loopList (items : List Int)
  | listDisplay (items : List Core.Module.TupleDispatch.Element)
  | flatAppend (receiver argument : TupleItem layout)
  | parallelItem (item : TupleItem layout)
  | call (callee : Expr layout) (arguments : List (Expr layout))
  deriving Repr

inductive Error where
  | scope (diagnostic : Source.Diagnostic)
  | moduleShape
  | bodyShape
  | protectedClassBaseProfile
  | unsupportedGenerator (path : BlockPath)
  | expressionShape
  | argumentProfile
  | unresolvedName (name : Name)
  | parameterProfile
  | parameterLayout (path : BlockPath)
  | scopeTree (path : BlockPath)
  | captureLayout (path : BlockPath)
  deriving Repr

inductive TupleItemTranslation (scope : Scope) : Source.Expr → TupleItem (frameLayout scope) → Prop where
  | integer (value : Int) : TupleItemTranslation scope (.integer value) (.literal (.int value))
  | boolean (value : Bool) : TupleItemTranslation scope (.boolean value) (.literal (.bool value))
  | none_ : TupleItemTranslation scope .none_ (.literal .none)
  | read {name slot} (translated : SlotTranslation scope name slot) :
      TupleItemTranslation scope (.name name) (.read slot)
  | global {name} (access : GlobalRead scope name) :
      TupleItemTranslation scope (.name name) (.global name)

inductive TupleItemsTranslation (scope : Scope) :
    List Source.Expr → List (TupleItem (frameLayout scope)) → Prop where
  | nil : TupleItemsTranslation scope [] []
  | cons {item items operand operands}
      (head : TupleItemTranslation scope item operand) (tail : TupleItemsTranslation scope items operands) :
      TupleItemsTranslation scope (item :: items) (operand :: operands)

/-- A linked subscript key or augmented-assignment right operand may be a
live name or a signed integer literal. Runtime checks the live value. -/
inductive TupleIndexKey (scope : Scope) : Source.Expr → TupleItem (frameLayout scope) → Prop where
  | literal {source value} (checked : Compile.ModuleEntry.integerLiteral? source = some value) :
      TupleIndexKey scope source (.literal (.int value))
  | name {name operand} (read : TupleItemTranslation scope (.name name) operand) :
      TupleIndexKey scope (.name name) operand

inductive TupleIndexTranslation (scope : Scope) : Source.Expr → TupleItem (frameLayout scope) →
    TupleItem (frameLayout scope) → Prop where
  | read {name key receiver index} (target : TupleItemTranslation scope (.name name) receiver)
      (checked : TupleIndexKey scope key index) :
      TupleIndexTranslation scope (.subscript (.name name) key) receiver index

inductive CapturedNullary (scope : Scope) : Source.Expr → Fin (frameLayout scope).captures → Prop where
  | call {name slot} (read : SlotTranslation scope name (.capture slot)) :
      CapturedNullary scope (.call (.name name) []) slot
  | callWith {name slot} (read : SlotTranslation scope name (.capture slot)) :
      CapturedNullary scope (.callWith (.name name) []) slot

mutual
  inductive ExprTranslation (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
    | integer (value : Int) : ExprTranslation scope (.integer value) (.integer value)
    | float64 {source value} (literal : Compile.ModuleEntry.Functions.DecimalCallLiteral source value) :
        ExprTranslation scope source (.float64 value)
    | capturedCallAdd {first second lhs rhs} (left : CapturedNullary scope first lhs)
        (right : CapturedNullary scope second rhs) :
        ExprTranslation scope (.binary .add first second) (.capturedCallInt .add lhs (.inr rhs))
    | capturedCallSub {first second lhs rhs} (left : CapturedNullary scope first lhs)
        (right : Compile.ModuleEntry.integerLiteral? second = some rhs) :
        ExprTranslation scope (.binary .sub first second) (.capturedCallInt .sub lhs (.inl rhs))
    | listDisplay {items values} (bounded : items.length ≤ 8)
        (checked : items.mapM Compile.ModuleEntry.Functions.Dictionary.atom? = some values) :
        ExprTranslation scope (.list_ items) (.listDisplay values)
    | dictionaryDisplay {entries values}
        (checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? = some values) :
        ExprTranslation scope (.dictionary entries) (.dictionaryDisplay values)
    | text {points value} (checked : Core.Text.ofPoints? points = some value) :
        ExprTranslation scope (.text points) (.text value)
    | read {name : Name} {slot : Slot (frameLayout scope)}
        (translated : SlotTranslation scope name slot) : ExprTranslation scope (.name name) (.read slot)
    | globalName {name : Name} (access : GlobalRead scope name) :
        ExprTranslation scope (.name name) (.globalName name)
    | readStockClass {name receiver} (read : ExprTranslation scope (.name name) receiver) :
        ExprTranslation scope (.attribute (.name name) "__class__") (.readStockClass receiver)
    | classIs {name expected receiver target} (read : ExprTranslation scope (.name name) receiver)
        (rhs : ExprTranslation scope (.name expected) target) :
        ExprTranslation scope (.comparison (.attribute (.name name) "__class__") [(.is_, .name expected)])
          (.classIs receiver target)
    | classValueIs {left right lhs rhs} (first : ExprTranslation scope (.name left) lhs)
        (second : ExprTranslation scope (.name right) rhs) :
        ExprTranslation scope (.comparison (.name left) [(.is_, .name right)]) (.classValueIs lhs rhs)
    | instanceDictionary {name receiver} (read : ExprTranslation scope (.name name) receiver) :
        ExprTranslation scope (.attribute (.name name) "__dict__") (.instanceDictionary receiver)
    | explicitTypeNew {r m n b s receiver subtype name bases namespaceArg}
        (read : ExprTranslation scope (.name r) receiver) (cls : ExprTranslation scope (.name m) subtype)
        (nm : ExprTranslation scope (.name n) name) (parents : ExprTranslation scope (.name b) bases)
        (space : ExprTranslation scope (.name s) namespaceArg) :
        ExprTranslation scope (.call (.attribute (.name r) "__new__") [.name m, .name n, .name b, .name s])
          (.explicitTypeNew receiver subtype name bases namespaceArg)
    | explicitTypeNewWith {r m n b s receiver subtype name bases namespaceArg}
        (read : ExprTranslation scope (.name r) receiver) (cls : ExprTranslation scope (.name m) subtype)
        (nm : ExprTranslation scope (.name n) name) (parents : ExprTranslation scope (.name b) bases)
        (space : ExprTranslation scope (.name s) namespaceArg) :
        ExprTranslation scope (.callWith (.attribute (.name r) "__new__")
          [(.positional, .name m), (.positional, .name n), (.positional, .name b), (.positional, .name s)])
            (.explicitTypeNew receiver subtype name bases namespaceArg)
    | readAttribute {name receiver field} (read : ExprTranslation scope (.name name) receiver)
        (ordinary : Class.readable field = true) :
        ExprTranslation scope (.attribute (.name name) field) (.readAttribute receiver field)
    | stockObjectNe {left right lhs rhs} (first : ExprTranslation scope (.name left) lhs)
        (second : ExprTranslation scope (.name right) rhs) :
        ExprTranslation scope (.comparison (.name left) [(.ne, .name right)]) (.stockObjectNe lhs rhs)
    | eqTuple {name left items right} (read : ExprTranslation scope (.name name) left)
        (checked : TupleItemsTranslation scope items right) :
        ExprTranslation scope (.comparison (.name name) [(.eq, .tuple items)]) (.eqTuple left right)
    | eqDictionary {name left entries right} (read : ExprTranslation scope (.name name) left)
        (checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? = some right) :
        ExprTranslation scope (.comparison (.name name) [(.eq, .dictionary entries)]) (.eqDictionary left right)
    | eqNames {left right lhs rhs} (first : ExprTranslation scope (.name left) lhs)
        (second : ExprTranslation scope (.name right) rhs) :
        ExprTranslation scope (.comparison (.name left) [(.eq, .name right)]) (.eqNames lhs rhs)
    | eqItemInt {name receiver points key right}
        (read : ExprTranslation scope (.name name) receiver) (decoded : Core.Text.ofPoints? points = some key) :
        ExprTranslation scope (.comparison (.subscript (.name name) (.text points)) [(.eq, .integer right)])
          (.eqItemInt receiver key right)
    | tupleIndex {source receiver index} (checked : TupleIndexTranslation scope source receiver index) :
        ExprTranslation scope source (.tupleIndex receiver index)
    | eqTupleIndexInt {source receiver index right}
        (checked : TupleIndexTranslation scope source receiver index) :
        ExprTranslation scope (.comparison source [(.eq, .integer right)]) (.eqTupleIndexInt receiver index right)
    | eqTupleLen {name argument callee actual right}
        (function : ExprTranslation scope (.name name) callee)
        (value : ExprTranslation scope (.name argument) actual) :
        ExprTranslation scope (.comparison (.call (.name name) [.name argument]) [(.eq, .integer right)])
          (.eqTupleLen callee actual right)
    | eqTupleLenWith {name argument callee actual right}
        (function : ExprTranslation scope (.name name) callee)
        (value : ExprTranslation scope (.name argument) actual) :
        ExprTranslation scope (.comparison (.callWith (.name name) [(.positional, .name argument)])
          [(.eq, .integer right)]) (.eqTupleLen callee actual right)
    | dictLacks {name receiver points key}
        (read : ExprTranslation scope (.name name) receiver) (decoded : Core.Text.ofPoints? points = some key) :
        ExprTranslation scope (.comparison (.text points) [(.notIn, .name name)]) (.dictLacks key receiver)
    | add {left right lhs rhs} (leftTranslation : ExprTranslation scope left lhs)
        (rightTranslation : ExprTranslation scope right rhs) :
        ExprTranslation scope (.binary .add left right) (.add lhs rhs)
    | tuple {items operands} (checked : TupleItemsTranslation scope items operands) :
        ExprTranslation scope (.tuple items) (.tuple operands)
    | mul {left right lhs rhs} (leftTranslation : ExprTranslation scope left lhs)
        (rightTranslation : ExprTranslation scope right rhs) :
        ExprTranslation scope (.binary .mul left right) (.mul lhs rhs)
    | call {callee arguments targetCallee targetArguments}
        (function : ExprTranslation scope callee targetCallee)
        (positional : ArgumentsTranslation scope arguments targetArguments) :
        ExprTranslation scope (.call callee arguments) (.call targetCallee targetArguments)
    | callWith {callee arguments targetCallee targetArguments}
        (function : ExprTranslation scope callee targetCallee)
        (positional : TaggedArgumentsTranslation scope arguments targetArguments) :
        ExprTranslation scope (.callWith callee arguments) (.call targetCallee targetArguments)

  inductive ArgumentsTranslation (scope : Scope) :
      List Source.Expr → List (Expr (frameLayout scope)) → Prop where
    | nil : ArgumentsTranslation scope [] []
    | cons {source sources target targets} (first : ExprTranslation scope source target)
        (rest : ArgumentsTranslation scope sources targets) :
        ArgumentsTranslation scope (source :: sources) (target :: targets)

  inductive TaggedArgumentsTranslation (scope : Scope) :
      List (Source.ArgumentKind × Source.Expr) → List (Expr (frameLayout scope)) → Prop where
    | nil : TaggedArgumentsTranslation scope [] []
    | cons {source sources target targets} (first : ExprTranslation scope source target)
        (rest : TaggedArgumentsTranslation scope sources targets) :
        TaggedArgumentsTranslation scope ((.positional, source) :: sources) (target :: targets)
end

def lowerSlot (scope : Scope) (name : Name) :
    Except Error {slot // SlotTranslation scope name slot} := do
  let some result := slot? scope name | throw (.unresolvedName name)
  return result

def lowerNameRead (scope : Scope) (allowGlobals : Bool) (name : Name) :
    Except Error {operand // TupleItemTranslation scope (.name name) operand} :=
  if implicit : allowGlobals = true ∧ scope.access name = some .implicitGlobal then
    .ok ⟨.global name, .global (.implicit implicit.2)⟩
  else if declared : allowGlobals = true ∧ scope.access name = some .declaredGlobal then
    .ok ⟨.global name, .global (.declared declared.2)⟩
  else (lowerSlot scope name).map fun slot => ⟨.read slot.val, .read slot.property⟩

def lowerTupleIndexKey (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {index // TupleIndexKey scope source index}
  | .name name => (lowerNameRead scope allowGlobals name).map fun read => ⟨read.val, .name read.property⟩
  | source =>
    match checked : Compile.ModuleEntry.integerLiteral? source with
    | some value => .ok ⟨.literal (.int value), .literal checked⟩
    | none => .error .expressionShape

inductive AppendArgument (scope : Scope) : Source.Expr → TupleItem (frameLayout scope) → Prop where
  | name {name read} (checked : TupleItemTranslation scope (.name name) read) :
      AppendArgument scope (.name name) read
  | literal {source value} (checked : Compile.ModuleEntry.Functions.Dictionary.atom? source = some value) :
      AppendArgument scope source (.literal value)

def lowerAppendArgument (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {argument // AppendArgument scope source argument}
  | .name name => (lowerNameRead scope allowGlobals name).map fun hit => ⟨hit.val, .name hit.property⟩
  | source => match checked : Compile.ModuleEntry.Functions.Dictionary.atom? source with
    | some value => .ok ⟨.literal value, .literal checked⟩
    | none => .error .expressionShape

inductive Append (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
  | plain {name source receiver item} (read : TupleItemTranslation scope (.name name) receiver)
      (argument : AppendArgument scope source item) :
      Append scope (.call (.attribute (.name name) "append") [source]) (.flatAppend receiver item)
  | tagged {name source receiver item} (read : TupleItemTranslation scope (.name name) receiver)
      (argument : AppendArgument scope source item) :
      Append scope (.callWith (.attribute (.name name) "append") [(.positional, source)]) (.flatAppend receiver item)

def lowerAppend (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {value // Append scope source value}
  | .call (.attribute (.name name) "append") [source] => do
    let receiver ← lowerNameRead scope allowGlobals name
    let argument ← lowerAppendArgument scope allowGlobals source
    return ⟨.flatAppend receiver.val argument.val, .plain receiver.property argument.property⟩
  | .callWith (.attribute (.name name) "append") [(.positional, source)] => do
    let receiver ← lowerNameRead scope allowGlobals name
    let argument ← lowerAppendArgument scope allowGlobals source
    return ⟨.flatAppend receiver.val argument.val, .tagged receiver.property argument.property⟩
  | _ => .error .bodyShape

def lowerTupleIndex (scope : Scope) (allowGlobals : Bool) (name : Name) (key : Source.Expr) :
    Except Error {operands : TupleItem (frameLayout scope) × TupleItem (frameLayout scope) //
      TupleIndexTranslation scope (.subscript (.name name) key) operands.1 operands.2} := do
  let receiver ← lowerNameRead scope allowGlobals name
  let index ← lowerTupleIndexKey scope allowGlobals key
  return ⟨(receiver.val, index.val), .read receiver.property index.property⟩

def lowerTupleItem (scope : Scope) (allowGlobals : Bool) : (item : Source.Expr) →
    Except Error {operand // TupleItemTranslation scope item operand}
  | .integer value => .ok ⟨.literal (.int value), .integer value⟩
  | .boolean value => .ok ⟨.literal (.bool value), .boolean value⟩
  | .none_ => .ok ⟨.literal .none, .none_⟩
  | .name name => lowerNameRead scope allowGlobals name
  | _ => .error .expressionShape

def lowerTupleItems (scope : Scope) (allowGlobals : Bool) : (items : List Source.Expr) →
    Except Error {operands // TupleItemsTranslation scope items operands}
  | [] => .ok ⟨[], .nil⟩
  | head :: tail => do
    let first ← lowerTupleItem scope allowGlobals head
    let remaining ← lowerTupleItems scope allowGlobals tail
    return ⟨first.val :: remaining.val, .cons first.property remaining.property⟩

def lowerDictionaryArgument (scope : Scope) (entries : List (Option Source.Expr × Source.Expr)) :
    Except Error {target // ExprTranslation scope (.dictionary entries) target} :=
  match checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? with
  | some values => .ok ⟨.dictionaryDisplay values, .dictionaryDisplay checked⟩
  | none => .error .expressionShape

mutual
  def lowerExprWith (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
      Except Error {target // ExprTranslation scope source target}
    | .integer value => .ok ⟨.integer value, .integer value⟩
    | .list_ items =>
      if bounded : items.length ≤ 8 then
        match checked : items.mapM Compile.ModuleEntry.Functions.Dictionary.atom? with
        | some values => .ok ⟨.listDisplay values, .listDisplay bounded checked⟩
        | none => .error .expressionShape
      else .error .expressionShape
    | .text points =>
      match checked : Core.Text.ofPoints? points with
      | some value => .ok ⟨.text value, .text checked⟩
      | none => .error .expressionShape
    | .name name => do
      let read ← lowerNameRead scope allowGlobals name
      match read with
      | ⟨.global global, evidence⟩ =>
        return ⟨.globalName global, by cases evidence with | global access => exact .globalName access⟩
      | ⟨.read slot, evidence⟩ =>
        return ⟨.read slot, by cases evidence with | read translated => exact .read translated⟩
      | ⟨.literal _, evidence⟩ => nomatch evidence
    | .attribute (.name name) "__class__" => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      return ⟨.readStockClass receiver.val, .readStockClass receiver.property⟩
    | .attribute (.name name) "__dict__" => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      return ⟨.instanceDictionary receiver.val, .instanceDictionary receiver.property⟩
    | .attribute (.name name) field => do
      if ordinary : Class.readable field = true then
        let receiver ← lowerExprWith scope allowGlobals (.name name)
        return ⟨.readAttribute receiver.val field, .readAttribute receiver.property ordinary⟩
      else throw .expressionShape
    | .comparison (.attribute (.name name) "__class__") [(.is_, .name expected)] => do
      if name == "__debug__" || expected == "__debug__" then throw .expressionShape else
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      let rhs ← lowerExprWith scope allowGlobals (.name expected)
      return ⟨.classIs receiver.val rhs.val, .classIs receiver.property rhs.property⟩
    | .comparison (.name left) [(.is_, .name right)] => do
      let lhs ← lowerExprWith scope allowGlobals (.name left)
      let rhs ← lowerExprWith scope allowGlobals (.name right)
      return ⟨.classValueIs lhs.val rhs.val, .classValueIs lhs.property rhs.property⟩
    | .comparison (.name left) [(.ne, .name right)] => do
      let lhs ← lowerExprWith scope allowGlobals (.name left)
      let rhs ← lowerExprWith scope allowGlobals (.name right)
      return ⟨.stockObjectNe lhs.val rhs.val, .stockObjectNe lhs.property rhs.property⟩
    | .comparison (.name left) [(.eq, .name right)] => do
      let lhs ← lowerExprWith scope allowGlobals (.name left)
      let rhs ← lowerExprWith scope allowGlobals (.name right)
      return ⟨.eqNames lhs.val rhs.val, .eqNames lhs.property rhs.property⟩
    | .comparison (.name name) [(.eq, .tuple items)] => do
      let left ← lowerExprWith scope allowGlobals (.name name)
      let right ← lowerTupleItems scope allowGlobals items
      return ⟨.eqTuple left.val right.val, .eqTuple left.property right.property⟩
    | .comparison (.name name) [(.eq, .dictionary entries)] => do
      let left ← lowerExprWith scope allowGlobals (.name name)
      match checked : entries.mapM Compile.ModuleEntry.Functions.Dictionary.entry? with
      | some right => return ⟨.eqDictionary left.val right, .eqDictionary left.property checked⟩
      | none => throw .expressionShape
    | .comparison (.subscript (.name name) (.text points)) [(.eq, .integer right)] => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      match decoded : Core.Text.ofPoints? points with
      | none => throw .expressionShape
      | some key => return ⟨.eqItemInt receiver.val key right, .eqItemInt receiver.property decoded⟩
    | .comparison (.subscript (.name name) index) [(.eq, .integer right)] => do
      let checked ← lowerTupleIndex scope allowGlobals name index
      return ⟨.eqTupleIndexInt checked.val.1 checked.val.2 right, .eqTupleIndexInt checked.property⟩
    | .subscript (.name name) index => do
      let checked ← lowerTupleIndex scope allowGlobals name index
      return ⟨.tupleIndex checked.val.1 checked.val.2, .tupleIndex checked.property⟩
    | .comparison (.call (.name name) [.name argument]) [(.eq, .integer right)] => do
      let callee ← lowerExprWith scope allowGlobals (.name name)
      let actual ← lowerExprWith scope allowGlobals (.name argument)
      return ⟨.eqTupleLen callee.val actual.val right, .eqTupleLen callee.property actual.property⟩
    | .comparison (.callWith (.name name) [(.positional, .name argument)]) [(.eq, .integer right)] => do
      let callee ← lowerExprWith scope allowGlobals (.name name)
      let actual ← lowerExprWith scope allowGlobals (.name argument)
      return ⟨.eqTupleLen callee.val actual.val right, .eqTupleLenWith callee.property actual.property⟩
    | .comparison (.text points) [(.notIn, .name name)] => do
      let receiver ← lowerExprWith scope allowGlobals (.name name)
      match decoded : Core.Text.ofPoints? points with
      | none => throw .expressionShape
      | some key => return ⟨.dictLacks key receiver.val, .dictLacks receiver.property decoded⟩
    | .binary .add left right => do
      let lhs ← lowerExprWith scope allowGlobals left
      let rhs ← lowerExprWith scope allowGlobals right
      return ⟨.add lhs.val rhs.val, .add lhs.property rhs.property⟩
    | .binary .mul left right => do
      let lhs ← lowerExprWith scope allowGlobals left
      let rhs ← lowerExprWith scope allowGlobals right
      return ⟨.mul lhs.val rhs.val, .mul lhs.property rhs.property⟩
    | .call callee arguments => do
      let function ← lowerExprWith scope allowGlobals callee
      let positional ← lowerArgumentsWith scope allowGlobals arguments
      return ⟨.call function.val positional.val, .call function.property positional.property⟩
    | .callWith callee arguments => do
      let function ← lowerExprWith scope allowGlobals callee
      let positional ← lowerTaggedArgumentsWith scope allowGlobals arguments
      return ⟨.call function.val positional.val, .callWith function.property positional.property⟩
    | _ => .error .expressionShape
  termination_by source => sizeOf source

  def lowerArgumentsWith (scope : Scope) (allowGlobals : Bool) : (sources : List Source.Expr) →
      Except Error {targets // ArgumentsTranslation scope sources targets}
    | [] => .ok ⟨[], .nil⟩
    | .dictionary entries :: rest => do
      let first ← lowerDictionaryArgument scope entries
      let tail ← lowerArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | source :: rest => do
      let first ← lowerExprWith scope allowGlobals source
      let tail ← lowerArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
  termination_by sources => sizeOf sources

  def lowerTaggedArgumentsWith (scope : Scope) (allowGlobals : Bool) : (sources : List (Source.ArgumentKind × Source.Expr)) →
      Except Error {targets // TaggedArgumentsTranslation scope sources targets}
    | [] => .ok ⟨[], .nil⟩
    | (.positional, .dictionary entries) :: rest => do
      let first ← lowerDictionaryArgument scope entries
      let tail ← lowerTaggedArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | (.positional, source) :: rest => do
      let first ← lowerExprWith scope allowGlobals source
      let tail ← lowerTaggedArgumentsWith scope allowGlobals rest
      return ⟨first.val :: tail.val, .cons first.property tail.property⟩
    | _ => .error .argumentProfile
  termination_by sources => sizeOf sources
end

def capturedNullary? (scope : Scope) : (source : Source.Expr) →
    Option {slot // CapturedNullary scope source slot}
  | .call (.name name) [] => do
    let some ⟨.capture slot, read⟩ := (lowerSlot scope name).toOption | none
    return ⟨slot, .call read⟩
  | .callWith (.name name) [] => do
    let some ⟨.capture slot, read⟩ := (lowerSlot scope name).toOption | none
    return ⟨slot, .callWith read⟩
  | _ => none

def capturedCallInt? (scope : Scope) : (source : Source.Expr) → Option {target // ExprTranslation scope source target}
  | .binary .add first second => do
    let lhs ← capturedNullary? scope first
    let rhs ← capturedNullary? scope second
    return ⟨.capturedCallInt .add lhs.val (.inr rhs.val), .capturedCallAdd lhs.property rhs.property⟩
  | .binary .sub first second => do
    let lhs ← capturedNullary? scope first
    if literal : (Compile.ModuleEntry.integerLiteral? second).isSome then
      return ⟨.capturedCallInt .sub lhs.val (.inl ((Compile.ModuleEntry.integerLiteral? second).get literal)),
        .capturedCallSub lhs.property (Option.some_get literal).symm⟩
    else none
  | _ => none

/-- Tuple and scalar dictionary displays at return sites use the same
checked operands as other reached displays, not prebuilt objects. -/
def lowerSimpleReturnExpr (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {target // ExprTranslation scope source target}
  | .call (.attribute (.name r) "__new__") [.name m, .name n, .name b, .name s] => do
    let read key := lowerExprWith scope allowGlobals (.name key)
    let (r, m, n, b, s) ← (·, ·, ·, ·, ·) <$> read r <*> read m <*> read n <*> read b <*> read s
    return ⟨.explicitTypeNew r.val m.val n.val b.val s.val,
      .explicitTypeNew r.property m.property n.property b.property s.property⟩
  | .callWith (.attribute (.name r) "__new__")
      [(.positional, .name m), (.positional, .name n), (.positional, .name b), (.positional, .name s)] => do
    let read key := lowerExprWith scope allowGlobals (.name key)
    let (r, m, n, b, s) ← (·, ·, ·, ·, ·) <$> read r <*> read m <*> read n <*> read b <*> read s
    return ⟨.explicitTypeNew r.val m.val n.val b.val s.val,
      .explicitTypeNewWith r.property m.property n.property b.property s.property⟩
  | .tuple items => (lowerTupleItems scope allowGlobals items).map fun checked =>
      ⟨.tuple checked.val, .tuple checked.property⟩
  | .dictionary entries => lowerDictionaryArgument scope entries
  | source =>
    match Compile.ModuleEntry.Functions.lowerDecimalCallLiteral? source with
    | some rounded => .ok ⟨.float64 rounded.val, .float64 rounded.property⟩
    | none => lowerExprWith scope allowGlobals source

def lowerReturnExpr (scope : Scope) (allowGlobals : Bool) (source : Source.Expr) :
    Except Error {target // ExprTranslation scope source target} :=
  match capturedCallInt? scope source with
  | some checked => .ok checked
  | none => lowerSimpleReturnExpr scope allowGlobals source

def lowerExpr (scope : Scope) := lowerExprWith scope false

def lowerArguments (scope : Scope) := lowerArgumentsWith scope false

def lowerTaggedArguments (scope : Scope) := lowerTaggedArgumentsWith scope false

abbrev TryAction (layout : Core.Closure.Layout) := Core.Closure.Try.Action layout (Expr layout)
abbrev TryPlan (layout : Core.Closure.Layout) := Core.Closure.Try.Plan layout (Expr layout) (Expr layout)
abbrev FinallyStep (layout : Core.Closure.Layout) := Core.Closure.Try.Finally.Step layout (Expr layout)

/-- Path references are resolved by a later code linker. Both the call
arguments and the capture operands retain their source order. -/
inductive Code : Core.Closure.Layout → Type where
  | ret {layout} (value : Expr layout) : Code layout
  | assert {layout} (test : Expr layout) (next : Code layout) : Code layout
  | assertCallEqual {layout} (callee : Expr layout) (expected : Value) (next : Code layout) : Code layout
  | assertFreeVars {layout} (receiver : Expr layout) (needle : List UInt32) (expected : Bool)
      (next : Code layout) : Code layout
  | assertCellVars {layout} (receiver : Expr layout) (needle : List UInt32) (next : Code layout) : Code layout
  | assertCodeNames {layout} (receiver : Expr layout) (needle : List UInt32) (next : Code layout) : Code layout
  | discardCall {layout} (callee : Expr layout) (arguments : List (Expr layout)) (next : Code layout) : Code layout
  | defineClass {layout} (destination : Slot layout) (plan : Class.Plan layout (Expr layout))
      (next : Code layout) : Code layout
  | defineClassMethod {layout} (destination : Slot layout) (plan : Class.Plan layout (Expr layout))
      (after : Class.Assignments layout) (name : Name) (path : BlockPath) (methodLayout : Core.Closure.Layout)
      (parameters : Parameters methodLayout) (captures : Fin methodLayout.captures → CaptureSlot layout)
      (body : Code methodLayout) (next : Code layout) : Code layout
  | mutate {layout} (mutation : Class.Mutation (Expr layout)) (next : Code layout) : Code layout
  | tryExcept {layout} (plan : TryPlan layout) (next : Code layout) : Code layout
  | tryFinally {layout} (body cleanup : List (FinallyStep layout)) (next : Code layout) : Code layout
  | tryBareElse {layout} (body handler otherwise : List (FinallyStep layout)) (next : Code layout) : Code layout
  | tryClass {layout} (destination : Fin layout.locals) (plan : Class.FixedPlan layout (Expr layout))
      (suite : TryPlan layout) (next : Code layout) : Code layout
  | tryCall {layout} (callee : Expr layout) (plan : TryPlan layout) (next : Code layout) : Code layout
  | assignGlobal {layout} (name : Name) (value : Expr layout) (next : Code layout) : Code layout
  | assign {layout} (destination : Slot layout) (value : Expr layout) (next : Code layout) : Code layout
  | closure {layout} (destination : Slot layout) (path : BlockPath) (childLayout : Core.Closure.Layout)
      (parameters : Parameters childLayout) (captures : Fin childLayout.captures → CaptureSlot layout)
      (child : Code childLayout) (next : Code layout) : Code layout

  /-- Return the child closure itself, or the result of invoking it with the supplied operands. -/
  | returnClosure {layout} (path : BlockPath) (childLayout : Core.Closure.Layout)
      (parameters : Parameters childLayout) (captures : Fin childLayout.captures → CaptureSlot layout)
      (child : Code childLayout) (arguments : Option (List (Expr layout))) : Code layout

/-- Child code paths in lexical preorder. -/
def Code.childPaths {layout : Core.Closure.Layout} : Code layout → List BlockPath
  | .ret _ => []
  | .assign _ _ next | .assignGlobal _ _ next | .assert _ next | .assertCallEqual _ _ next
  | .assertFreeVars _ _ _ next
  | .assertCellVars _ _ next | .assertCodeNames _ _ next | .discardCall _ _ next
  | .tryExcept _ next | .tryFinally _ _ next | .tryBareElse _ _ _ next | .tryCall _ _ next | .tryClass _ _ _ next
  | .defineClass _ _ next | .mutate _ next => next.childPaths
  | .closure _ path _ _ _ child next | .defineClassMethod _ _ _ _ path _ _ _ child next =>
    path :: (child.childPaths ++ next.childPaths)
  | .returnClosure path _ _ _ child _ => path :: child.childPaths

def fixed (parameter : Source.Parameter) : Bool :=
  parameter.defaultValue.isNone && parameter.annotation.isNone &&
    match parameter.kind with
    | .positionalOnly | .positionalOrKeyword => true
    | _ => false

def checkParameters (scope : Scope) (declaration : List Source.Parameter) :
    Except Error {target : Parameters (frameLayout scope) // declaration.all fixed = true ∧
      target.slots.map (parameterName scope) = declaration.map Source.Parameter.name} := do
  if profile : declaration.all fixed = true then
    if names : scope.context.parameters = declaration.map Source.Parameter.name then
      let some checked := Source.Closure.Frame.parameterLayout? scope
        | throw (.parameterLayout scope.context.path)
      return ⟨parameters checked, profile, (parameters_order checked).trans names⟩
    else throw (.scopeTree scope.context.path)
  else throw .parameterProfile

def savedIntFormal (parameter : Source.Parameter) : Bool :=
  parameter.annotation.isNone &&
    match parameter.kind with | .positionalOnly | .positionalOrKeyword => true | _ => false

def savedIntValues? (declaration : List Source.Parameter) : Option (List Value) :=
  (declaration.dropWhile (·.defaultValue.isNone)).mapM fun parameter => match parameter.defaultValue with
    | some (.integer value) => some (.int value)
    | _ => none

/-- Save a nonempty trailing suffix of exact integer literals on an
undecorated module definition's bounded positional layout, in declaration
order and including owned parameter cells. No default expression runs at call time. -/
def savedIntDefaults? (scope : Scope) (declaration : List Source.Parameter) :
    Option (Σ formals : Parameters (frameLayout scope), Core.Closure.Call.PositionalDefaults formals) := do
  unless declaration.length ≤ Core.Closure.Call.PositionalDefaults.integerSuffixParameterLimit &&
      scope.context.parameters == declaration.map Source.Parameter.name &&
      declaration.all savedIntFormal do none
  let values ← savedIntValues? declaration
  let checked ← Source.Closure.Frame.parameterLayout? scope
  let formals := parameters checked
  if fits : values.length ≤ formals.slots.length then
    let saved : Core.Closure.Call.PositionalDefaults formals := ⟨values, fits⟩
    if saved.integerSuffixProfile then some ⟨formals, saved⟩ else none
  else none

/-- Exact integer defaults belong only to the checked fixed prefix. The
last declaration is a single unannotated, default-free local `*rest`. -/
def savedIntCollector? (scope : Scope) (declaration : List Source.Parameter) :
    Option (Σ formals : Parameters (frameLayout scope), Core.Closure.Call.PositionalDefaults formals) := do
  let rest ← declaration.getLast?
  let .varPositional := rest.kind | none
  let fixed := declaration.dropLast
  unless rest.annotation.isNone && rest.defaultValue.isNone && fixed.all savedIntFormal &&
      declaration.length ≤ Core.Closure.Call.PositionalDefaults.integerSuffixParameterLimit &&
      scope.context.parameters == declaration.map Source.Parameter.name do none
  let values ← savedIntValues? fixed
  let checked ← Source.Closure.Frame.parameterLayout? scope
  let formals := parameters checked
  if fits : values.length ≤ formals.slots.length then
    let saved : Core.Closure.Call.PositionalDefaults formals := ⟨values, fits⟩
    if saved.collectorFixed?.isSome then some ⟨formals, saved⟩ else none
  else none

/-- The bounded source profile has exactly one unannotated `*rest`
formal, in an ordinary local slot. Fixed prefixes, keyword collectors,
and captured collector slots are not part of this checker. -/
def positionalCollector? (scope : Scope) : List Source.Parameter → Option (Parameters (frameLayout scope))
  | [parameter] => do
    let .varPositional := parameter.kind | none
    unless parameter.defaultValue.isNone && parameter.annotation.isNone &&
        scope.context.parameters == [parameter.name] do none
    let some ⟨.local slot, _⟩ := (lowerSlot scope parameter.name).toOption | none
    return ⟨[.local slot], by simp⟩
  | _ => none

/-- Lay out the fixed formals and optional keyword-dict formal of one
retained hook. This is not a call binder. -/
def hookFormals? (arity : Nat) (scope : Scope) (source : List Source.Parameter) :
    Option (Parameters (frameLayout scope) × Option Name) := do
  let positional := source.take arity
  if positional.length != arity || !positional.all fixed then none else
    let keywords ← match source.drop arity with
      | [] => some none
      | [rest] => match rest.kind with
        | .varKeyword => if rest.defaultValue.isNone && rest.annotation.isNone then some (some rest.name) else none
        | _ => none
      | _ => none
    if scope.context.parameters != source.map Source.Parameter.name then none else
      let checked ← Source.Closure.Frame.parameterLayout? scope
      return (parameters checked, keywords)

inductive Assignment : Source.Stmt → Name → Source.Expr → Prop where
  | simple (name : Name) (value : Source.Expr) : Assignment (.assign name value) name value
  | singleTarget (name : Name) (value : Source.Expr) : Assignment (.assignTargets [.name name] value) name value

def assignment? : (source : Source.Stmt) →
    Option {binding : Name × Source.Expr // Assignment source binding.1 binding.2}
  | .assign name value => some ⟨(name, value), .simple name value⟩
  | .assignTargets [.name name] value => some ⟨(name, value), .singleTarget name value⟩
  | _ => none

def isNamedCall : Source.Expr → Bool
  | .call (.name _) _ | .callWith (.name _) _ => true
  | _ => false

inductive FreeVarsTest : Source.Expr → Name → List UInt32 → Bool → Prop where
  | contains (function : Name) (name : List UInt32) :
      FreeVarsTest
        (.comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_freevars")])
        function name true
  | excludes (function : Name) (name : List UInt32) :
      FreeVarsTest
        (.comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_freevars")])
        function name false

def freeVarsTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 × Bool // FreeVarsTest source test.1 test.2.1 test.2.2}
  | .comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_freevars")] =>
    some ⟨(function, name, true), .contains function name⟩
  | .comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_freevars")] =>
    some ⟨(function, name, false), .excludes function name⟩
  | _ => none

inductive CellVarsTest : Source.Expr → Name → List UInt32 → Prop where
  | excludes (function : Name) (name : List UInt32) :
      CellVarsTest
        (.comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_cellvars")])
        function name

def cellVarsTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 // CellVarsTest source test.1 test.2}
  | .comparison (.text name) [(.notIn, .attribute (.attribute (.name function) "__code__") "co_cellvars")] =>
    some ⟨(function, name), .excludes function name⟩
  | _ => none

inductive CodeNamesTest : Source.Expr → Name → List UInt32 → Prop where
  | contains (function : Name) (name : List UInt32) :
      CodeNamesTest
        (.comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_names")])
        function name

def codeNamesTest? : (source : Source.Expr) →
    Option {test : Name × List UInt32 // CodeNamesTest source test.1 test.2}
  | .comparison (.text name) [(.in_, .attribute (.attribute (.name function) "__code__") "co_names")] =>
    some ⟨(function, name), .contains function name⟩
  | _ => none

/-- A terminal lambda either returns its descriptor or is called immediately
with positional operands evaluated in the surrounding frame. -/
inductive TerminalLambda (scope : Scope) :
    Source.Expr → List Source.Parameter → Source.Expr → Option (List (Expr (frameLayout scope))) → Prop where
  | value (declaration : List Source.Parameter) (body : Source.Expr) :
      TerminalLambda scope (.lambda declaration body) declaration body none
  | call {declaration body arguments operands} (positional : ArgumentsTranslation scope arguments operands) :
      TerminalLambda scope (.call (.lambda declaration body) arguments) declaration body (some operands)
  | callWith {declaration body arguments operands}
      (positional : TaggedArgumentsTranslation scope arguments operands) :
      TerminalLambda scope (.callWith (.lambda declaration body) arguments) declaration body (some operands)

private theorem TerminalLambda.body_lt {scope : Scope} {source declaration body arguments}
    (shape : TerminalLambda scope source declaration body arguments) : sizeOf body < sizeOf source := by
  cases shape <;> simp <;> omega

private def terminalLambda? (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Option (Except Error {result : List Source.Parameter × Source.Expr × Option (List (Expr (frameLayout scope))) //
      TerminalLambda scope source result.1 result.2.1 result.2.2})
  | .lambda declaration body => some (.ok ⟨(declaration, body, none), .value declaration body⟩)
  | .call (.lambda declaration body) arguments => some do
    let positional ← lowerArgumentsWith scope allowGlobals arguments
    return ⟨(declaration, body, some positional.val), .call positional.property⟩
  | .callWith (.lambda declaration body) arguments => some do
    let positional ← lowerTaggedArgumentsWith scope allowGlobals arguments
    return ⟨(declaration, body, some positional.val), .callWith positional.property⟩
  | _ => none

inductive TryTest (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
  | operand {source test} (translated : ExprTranslation scope source test) : TryTest scope source test
  | boolean (value : Bool) : TryTest scope (.boolean value) (.boolean value)
  | eqInt {name left} (translated : ExprTranslation scope (.name name) left) (right : Int) :
      TryTest scope (.comparison (.name name) [(.eq, .integer right)]) (.eqInt left right)

def tryTest (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {test // TryTest scope source test}
  | .boolean value => .ok ⟨.boolean value, .boolean value⟩
  | .comparison (.name name) [(.eq, .integer right)] =>
    (lowerExprWith scope allowGlobals (.name name)).map fun left =>
      ⟨.eqInt left.val right, .eqInt left.property right⟩
  | source => (lowerExprWith scope allowGlobals source).map fun test => ⟨test.val, .operand test.property⟩

inductive AssertionTests (scope : Scope) : List Source.Expr → List (Expr (frameLayout scope)) → Prop where
  | nil : AssertionTests scope [] []
  | cons {source rest test tests} (head : TryTest scope source test)
      (tail : AssertionTests scope rest tests) : AssertionTests scope (source :: rest) (test :: tests)

def assertionTests (scope : Scope) (allowGlobals : Bool) : (source : List Source.Expr) →
    Except Error {tests // AssertionTests scope source tests}
  | [] => .ok ⟨[], .nil⟩
  | head :: tail => do
    let first ← tryTest scope allowGlobals head
    let rest ← assertionTests scope allowGlobals tail
    return ⟨first.val :: rest.val, .cons first.property rest.property⟩

/-- One test, or a flat conjunction of two or three tests. -/
def integerAssertionTests : Source.Expr → List Source.Expr
  | .booleanOp .and_ (first :: second :: rest) => first :: second :: rest
  | source => [source]

/-- The operand translator still checks the expression and the executor only
accepts exact integers on the reached message path. -/
def integerAssertionMessage : Source.Expr → Bool
  | .integer _ | .name _ | .binary .add _ _ => true
  | _ => false

def namedIdentityTest : Source.Expr → Bool
  | .comparison (.attribute (.name _) "__class__") [(.is_, .name _)]
  | .comparison (.name _) [(.is_, .name _)] => true
  | _ => false

def namedIntegerTest : Source.Expr → Bool
  | .comparison (.name _) [(.eq, .integer _)] => true
  | _ => false

/-- The tuple-message profile requires a checked identity test. Other
members may be identity tests or named integer comparisons. -/
def identityTupleTests : Source.Expr → Bool
  | .booleanOp .and_ (first :: second :: rest) =>
    let tests := first :: second :: rest
    rest.length ≤ 1 && tests.any namedIdentityTest &&
      tests.all (fun test => namedIdentityTest test || namedIntegerTest test)
  | _ => false

/-- Bounded suites commit same-frame writes and assertions. A bare raise
uses the active exception supplied by the selected handler. -/
inductive TrySuite (scope : Scope) : List Source.Stmt → List (TryAction (frameLayout scope)) → Prop where
  | nil : TrySuite scope [] []
  | pass {rest actions} (tail : TrySuite scope rest actions) : TrySuite scope (.pass :: rest) actions
  | store {statement name source rest slot value actions} (assignment : Assignment statement name source)
      (destination : SlotTranslation scope name slot) (translated : ExprTranslation scope source value)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (statement :: rest) (.store slot value :: actions)
  | append {source value rest actions} (checked : Append scope source value)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (.expression source :: rest) (.discard value :: actions)
  | storeAttribute {name field source receiver value rest actions}
      (rhs : ExprTranslation scope source value) (target : ExprTranslation scope (.name name) receiver)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (.assignTargets [.attribute (.name name) field] source :: rest)
        (.storeAttribute receiver field value :: actions)
  | assert {source test rest actions} (translated : TryTest scope source test)
      (tail : TrySuite scope rest actions) :
      TrySuite scope (.assert_ source none :: rest) (.assert test :: actions)
  | assertMessage {source test message text rest actions} (translated : TryTest scope source test)
      (payload : ExprTranslation scope message text) (tail : TrySuite scope rest actions) :
      TrySuite scope (.assert_ source (some message) :: rest) (.assert test (some text) :: actions)
  | reraise {rest actions} (tail : TrySuite scope rest actions) :
      TrySuite scope (.raise_ none none :: rest) (.reraise :: actions)

def trySuite (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.Stmt) → Except Error {actions // TrySuite scope source actions}
  | [] => .ok ⟨[], .nil⟩
  | .pass :: rest => do
    let tail ← trySuite scope allowGlobals rest
    return ⟨tail.val, .pass tail.property⟩
  | .expression source :: rest => do
    let append ← lowerAppend scope allowGlobals source
    let tail ← trySuite scope allowGlobals rest
    return ⟨.discard append.val :: tail.val, .append append.property tail.property⟩
  | .assignTargets [.attribute (.name name) field] source :: rest => do
    let value ← lowerExprWith scope allowGlobals source
    let receiver ← lowerExprWith scope allowGlobals (.name name)
    let tail ← trySuite scope allowGlobals rest
    return ⟨.storeAttribute receiver.val field value.val :: tail.val,
      .storeAttribute value.property receiver.property tail.property⟩
  | .assert_ source none :: rest => do
    let test ← tryTest scope allowGlobals source
    let tail ← trySuite scope allowGlobals rest
    return ⟨.assert test.val :: tail.val, .assert test.property tail.property⟩
  | .assert_ source (some message) :: rest => do
    let test ← tryTest scope allowGlobals source
    let payload ← lowerExprWith scope allowGlobals message
    let tail ← trySuite scope allowGlobals rest
    return ⟨.assert test.val (some payload.val) :: tail.val, .assertMessage test.property payload.property tail.property⟩
  | .raise_ none none :: rest => do
    let tail ← trySuite scope allowGlobals rest
    return ⟨.reraise :: tail.val, .reraise tail.property⟩
  | statement :: rest => do
    let some ⟨(name, source), assignment⟩ := assignment? statement | throw .bodyShape
    let destination ← lowerSlot scope name
    let value ← lowerExprWith scope allowGlobals source
    let tail ← trySuite scope allowGlobals rest
    return ⟨.store destination.val value.val :: tail.val,
      .store assignment destination.property value.property tail.property⟩

open Core.Closure.Try (Filter Handler)

inductive TryNames (scope : Scope) : List Source.Expr → List (Expr (frameLayout scope)) → Prop where
  | nil : TryNames scope [] []
  | cons {name rest first names} (read : ExprTranslation scope (.name name) first)
      (tail : TryNames scope rest names) :
      TryNames scope (.name name :: rest) (first :: names)

def tryNames (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.Expr) → Except Error {names // TryNames scope source names}
  | [] => .ok ⟨[], .nil⟩
  | .name name :: rest => do
    let first ← lowerExprWith scope allowGlobals (.name name)
    let tail ← tryNames scope allowGlobals rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩
  | _ => .error .bodyShape

inductive TryFilter (scope : Scope) : Source.Expr → Filter (Expr (frameLayout scope)) → Prop where
  | named {name value} (read : ExprTranslation scope (.name name) value) :
      TryFilter scope (.name name) (.named value)
  | tuple {names values} (reads : TryNames scope names values) :
      TryFilter scope (.tuple names) (.tuple values)

def tryFilter (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {filter // TryFilter scope source filter}
  | .name name => (lowerExprWith scope allowGlobals (.name name)).map fun value =>
    ⟨.named value.val, .named value.property⟩
  | .tuple names => (tryNames scope allowGlobals names).map fun values =>
    ⟨.tuple values.val, .tuple values.property⟩
  | _ => .error .bodyShape

abbrev TryHandler (layout : Core.Closure.Layout) := Handler layout (Expr layout) (Expr layout)

inductive TryHandlers (scope : Scope) : List Source.ExceptHandler →
    List (TryHandler (frameLayout scope)) → Prop where
  | nil : TryHandlers scope [] []
  | bare {body actions} (suite : TrySuite scope body actions) :
      TryHandlers scope [⟨none, none, body⟩] [⟨none, actions⟩]
  | filtered {test body actions filter rest handlers} (expression : TryFilter scope test filter)
      (suite : TrySuite scope body actions) (tail : TryHandlers scope rest handlers) :
      TryHandlers scope (⟨some test, none, body⟩ :: rest) (⟨some filter, actions⟩ :: handlers)

def tryHandlers (scope : Scope) (allowGlobals : Bool) :
    (source : List Source.ExceptHandler) → Except Error {handlers // TryHandlers scope source handlers}
  | [] => .ok ⟨[], .nil⟩
  | [⟨none, none, body⟩] => (trySuite scope allowGlobals body).map fun suite =>
    ⟨[⟨none, suite.val⟩], .bare suite.property⟩
  | ⟨some test, none, body⟩ :: rest => do
    let filter ← tryFilter scope allowGlobals test
    let suite ← trySuite scope allowGlobals body
    let tail ← tryHandlers scope allowGlobals rest
    return ⟨⟨some filter.val, suite.val⟩ :: tail.val, .filtered filter.property suite.property tail.property⟩
  | _ => .error .bodyShape

def classRead? (parent child : Scope) :
    Source.Expr → Option (Class.Read (frameLayout parent))
  | .name name => do
    if Class.reserved name then none else
      match child.access name with
      | some .className => some (.namespaceName name)
      | some (.classFree origin) =>
        match Source.Closure.Slot.find? parent ⟨name, origin⟩ with
        | some (.owned index _ _) => some (.capture name (.owned index))
        | some (.forwarded index _ _) => some (.capture name (.forwarded index))
        | none => none
      | _ => none
  | source => (Compile.ModuleEntry.Functions.Dictionary.atom? source).map .literal

def classAssignments? (parent child : Scope) :
    List Source.Stmt → Option (List (String × Class.Read (frameLayout parent)))
  | [] => some []
  | .pass :: rest => classAssignments? parent child rest
  | .assign name value :: rest | .assignTargets [.name name] value :: rest => do
    if Class.reserved name || child.access name != some .className then none else
      let read ← classRead? parent child value
      let tail ← classAssignments? parent child rest
      return (name, read) :: tail
  | _ => none

def classBase? (scope : Scope) (allowGlobals : Bool) :
    List Source.Expr → Option (Option (Expr (frameLayout scope)))
  | [] => some none
  | [.none_] => some (some .none)
  | [.boolean value] => some (some (.boolean value))
  | [.name name] =>
    (lowerExprWith scope allowGlobals (.name name)).toOption.map (some ∘ Subtype.val)
  | [.integer value] => some (some (.integer value))
  | [.call (.name name) []] =>
    (lowerExprWith scope allowGlobals (.call (.name name) [])).toOption.map (some ∘ Subtype.val)
  | [.callWith (.name name) []] =>
    (lowerExprWith scope allowGlobals (.callWith (.name name) [])).toOption.map (some ∘ Subtype.val)
  | _ => none

def classPlan? (parent child : Scope) (allowGlobals : Bool) (name : Name)
    (bases : List Source.Expr) (body : List Source.Stmt) : Option (Class.Plan (frameLayout parent) (Expr (frameLayout parent))) := do
  if child.context.kind != .class_ || Class.reserved name then none else
    let base ← classBase? parent allowGlobals bases
    let assignments ← classAssignments? parent child body
    return ⟨name, base.toList.map .single, assignments, none, none, none, []⟩

def fixedClassHeader : List Source.Expr → Bool
  | [] => true
  | [.name name] | [.starred (.name name)] => name != "__debug__"
  | _ => false

def fixedClassPlan? (parent child : Scope) (allowGlobals : Bool) (name : Name)
    (bases : List Source.Expr) (body : List Source.Stmt) :
    Option (Class.FixedPlan (frameLayout parent) (Expr (frameLayout parent))) := do
  if !fixedClassHeader bases || body.length > 32 || child.context.kind != .class_ || Class.reserved name then none else
    let read operand expand := (lowerExprWith parent allowGlobals (.name operand)).toOption.map fun checked =>
      (some checked.val, expand)
    let (base, expand) ← match bases with
      | [] => some (none, false)
      | [.name operand] => read operand false
      | [.starred (.name operand)] => read operand true
      | _ => none
    let assignments ← classAssignments? parent child body
    return ⟨name, base, assignments, expand⟩

structure ClassMethodSource (source : List Source.Stmt) where
  before : List Source.Stmt
  name : Name
  parameters : List Source.Parameter
  body : List Source.Stmt
  after : List Source.Stmt
  shape : source = before ++ .functionDef name parameters body [] none :: after

theorem ClassMethodSource.body_lt {source : List Source.Stmt} (method : ClassMethodSource source) :
    sizeOf method.body < sizeOf source := by
  obtain ⟨before, name, parameters, body, after, rfl⟩ := method
  have member : Source.Stmt.functionDef name parameters body [] none ∈
      before ++ .functionDef name parameters body [] none :: after := by simp
  have smaller := List.sizeOf_lt_of_mem member
  simp at smaller ⊢
  omega

def classMethod? : (source : List Source.Stmt) → Option (ClassMethodSource source)
  | [] => none
  | .functionDef name parameters body [] none :: rest => some ⟨[], name, parameters, body, rest, rfl⟩
  | statement :: rest => (classMethod? rest).map fun method =>
      ⟨statement :: method.before, method.name, method.parameters, method.body, method.after,
        congrArg (List.cons statement) method.shape⟩

def methodPlan? (parent child : Scope) (allowGlobals : Bool) (name : Name) (bases : List Source.Expr)
    {source : List Source.Stmt} (method : ClassMethodSource source) :
    Option (Class.Plan (frameLayout parent) (Expr (frameLayout parent)) × Class.Assignments (frameLayout parent)) := do
  if (Class.reserved method.name && method.name != "__init__" && method.name != "__call__") ||
      child.access method.name != some .className then none
  else
    let plan ← classPlan? parent child allowGlobals name bases method.before
    let after ← classAssignments? parent child method.after
    return (plan, after)

def mutationOperand? (scope : Scope) (allowGlobals : Bool) :
    Source.Expr → Option (Expr (frameLayout scope))
  | .none_ => some .none
  | .boolean value => some (.boolean value)
  | value =>
    match value with
    | .integer _ | .text _ | .name _ | .attribute (.name _) _
    | .call (.name _) [] | .callWith (.name _) [] =>
      (lowerExprWith scope allowGlobals value).toOption.map Subtype.val
    | _ => none

def mutation? (scope : Scope) (allowGlobals : Bool) :
    Source.Stmt → Option (Class.Mutation (Expr (frameLayout scope)))
  | .assignTargets [.attribute target "__dict__"] source => do
    let value ← match source with
      | .dictionary entries => (lowerDictionaryArgument scope entries).toOption.map Subtype.val
      | _ => mutationOperand? scope allowGlobals source
    let receiver ← mutationOperand? scope allowGlobals target
    return .replaceDictionary receiver value
  | .deleteTargets [.attribute target "__dict__"] => do
    let receiver ← mutationOperand? scope allowGlobals target
    return .deleteDictionary receiver
  | .assignTargets [.attribute (.name name) field] source => do
    if Class.reserved field then none else
      let value ← mutationOperand? scope allowGlobals source
      let receiver ← mutationOperand? scope allowGlobals (.name name)
      return .storeAttribute receiver field value
  | .assignTargets [.subscript target index] source => do
    let value ← mutationOperand? scope allowGlobals source
    let receiver ← mutationOperand? scope allowGlobals target
    let key ← mutationOperand? scope allowGlobals index
    return .storeItem receiver key value
  | .deleteTargets [.subscript target index] => do
    let receiver ← mutationOperand? scope allowGlobals target
    let key ← mutationOperand? scope allowGlobals index
    return .deleteItem receiver key
  | _ => none

def deadAssertion : Source.Stmt → Bool
  | .assert_ _ none => true
  | _ => false

def nullaryCallName? : Source.Expr → Option Name
  | .call (.name name) [] | .callWith (.name name) [] => some name
  | _ => none

def numericComparisonLiteral? : Source.Expr → Option Value
  | .integer value => some (.int value)
  | .boolean value => some (.bool value)
  | _ => none

/-- Exactly one named nullary call, on the left of one stock numeric equality. -/
def callEquality? : Source.Expr → Option (Name × Value)
  | .comparison callee [(.eq, source)] => do
    return (← nullaryCallName? callee, ← numericComparisonLiteral? source)
  | _ => none

inductive AssertionConjunct (layout : Core.Closure.Layout) where
  | readEq (operand : Expr layout) (expected : Int)
  | callEq (callee : Expr layout) (expected : Value)
  | identity (test : Expr layout)

/-- Emit a chain of existing assertion continuations, in source order. A
later operand is code, not a value computed in preparation for the first. -/
def emitConjuncts {layout : Core.Closure.Layout} : List (AssertionConjunct layout) → Code layout → Code layout
  | [], next => next
  | .readEq operand expected :: rest, next => .assert (.eqInt operand expected) (emitConjuncts rest next)
  | .callEq callee expected :: rest, next => .assertCallEqual callee expected (emitConjuncts rest next)
  | .identity test :: rest, next => .assert test (emitConjuncts rest next)

inductive ChecksConjunct (scope : Scope) : Source.Expr → AssertionConjunct (frameLayout scope) → Prop where
  | read {name operand expected} (checked : ExprTranslation scope (.name name) operand) :
      ChecksConjunct scope (.comparison (.name name) [(.eq, .integer expected)]) (.readEq operand expected)
  | call {source name callee expected} (shape : callEquality? source = some (name, expected))
      (notFormal : scope.context.parameters.contains name = false)
      (checked : ExprTranslation scope (.name name) callee) :
      ChecksConjunct scope source (.callEq callee expected)
  | identity {source test} (shape : namedIdentityTest source = true)
      (checked : ExprTranslation scope source test) : ChecksConjunct scope source (.identity test)
  | noneIdentity {name operand} (checked : ExprTranslation scope (.name name) operand) :
      ChecksConjunct scope (.comparison (.name name) [(.is_, .none_)])
        (.identity (.isNone operand))

def checkConjunct (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {result : AssertionConjunct (frameLayout scope) // ChecksConjunct scope source result}
  | .comparison (.name name) [(.eq, .integer expected)] => do
    let operand ← lowerExprWith scope allowGlobals (.name name)
    return ⟨.readEq operand.val expected, .read operand.property⟩
  | .comparison (.name name) [(.is_, .none_)] => do
    let operand ← lowerExprWith scope allowGlobals (.name name)
    return ⟨.identity (.isNone operand.val), .noneIdentity operand.property⟩
  | source => do
    if identity : namedIdentityTest source = true then
      let test ← lowerExprWith scope allowGlobals source
      return ⟨.identity test.val, .identity identity test.property⟩
    match shape : callEquality? source with
    | some (name, expected) =>
      if notFormal : scope.context.parameters.contains name = false then
        let callee ← lowerExprWith scope allowGlobals (.name name)
        return ⟨.callEq callee.val expected, .call shape notFormal callee.property⟩
      else throw .expressionShape
    | none => throw .expressionShape

inductive ChecksConjuncts (scope : Scope) : List Source.Expr → List (AssertionConjunct (frameLayout scope)) → Prop where
  | nil : ChecksConjuncts scope [] []
  | cons {source rest head tail} (checked : ChecksConjunct scope source head)
      (remaining : ChecksConjuncts scope rest tail) : ChecksConjuncts scope (source :: rest) (head :: tail)

def checkConjuncts (scope : Scope) (allowGlobals : Bool) : (source : List Source.Expr) →
    Except Error {result // ChecksConjuncts scope source result}
  | [] => .ok ⟨[], .nil⟩
  | first :: rest => do
    let operand ← checkConjunct scope allowGlobals first
    let tail ← checkConjuncts scope allowGlobals rest
    return ⟨operand.val :: tail.val, .cons operand.property tail.property⟩

/-- Only the linked name addition and subtraction profile; the module
runner's broader arithmetic and mutable-container rules are separate. -/
def linkedAugment? : Source.BinaryOperator → Option IntegerAugment
  | .add => some .add
  | .sub => some .sub
  | _ => none

def loopList? (elements : List Source.Expr) : Option (List Int) :=
  if elements.length ≤ 8 then elements.mapM Compile.ModuleEntry.integerLiteral? else none

inductive ForSource (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Bool → Prop where
  | name {name value} (read : ExprTranslation scope (.name name) value) : ForSource scope (.name name) value false
  | text {points value} (read : ExprTranslation scope (.text points) value) : ForSource scope (.text points) value false
  | tuple {items values} (bounded : items.length ≤ 8) (checked : TupleItemsTranslation scope items values) :
      ForSource scope (.tuple items) (.freshTuple values) false
  | list {elements items} (checked : loopList? elements = some items) :
      ForSource scope (.list_ elements) (.loopList items) true

def forSource (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {input : Expr (frameLayout scope) × Bool // ForSource scope source input.1 input.2}
  | .name name => (lowerExprWith scope allowGlobals (.name name)).map fun item => ⟨(item.val, false), .name item.property⟩
  | .text points => (lowerExprWith scope allowGlobals (.text points)).map fun item => ⟨(item.val, false), .text item.property⟩
  | .tuple items =>
    if bounded : items.length ≤ 8 then (lowerTupleItems scope allowGlobals items).map fun checked =>
      ⟨(.freshTuple checked.val, false), .tuple bounded checked.property⟩
    else .error .bodyShape
  | .list_ elements => match checked : loopList? elements with
    | some items => .ok ⟨(.loopList items, true), .list checked⟩
    | none => .error .bodyShape
  | _ => .error .bodyShape

inductive BranchTest (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
  | boolean (value : Bool) : BranchTest scope (.boolean value) (.boolean value)
  | one : BranchTest scope (.integer 1) (.boolean true)
  | equal {left right value} (read : ExprTranslation scope (.comparison (.name left) [(.eq, .name right)]) value) :
      BranchTest scope (.comparison (.name left) [(.eq, .name right)]) value
  | positive {name value} (read : TupleItemTranslation scope (.name name) value) :
      BranchTest scope (.comparison (.name name) [(.gt, .integer 0)]) (.greaterInt value 0)

def branchTest (scope : Scope) (allowGlobals : Bool) :
    (source : Source.Expr) → Except Error {input // BranchTest scope source input}
  | .boolean value => .ok ⟨.boolean value, .boolean value⟩
  | .integer 1 => .ok ⟨.boolean true, .one⟩
  | .comparison (.name left) [(.eq, .name right)] =>
    (lowerExprWith scope allowGlobals (.comparison (.name left) [(.eq, .name right)])).map fun item =>
      ⟨item.val, .equal item.property⟩
  | .comparison (.name name) [(.gt, .integer 0)] =>
    (lowerNameRead scope allowGlobals name).map fun item => ⟨.greaterInt item.val 0, .positive item.property⟩
  | _ => .error .bodyShape

inductive ParallelTargets (scope : Scope) :
    List Source.Target → List (Core.Closure.Try.Finally.Destination (frameLayout scope)) → Prop where
  | nil : ParallelTargets scope [] []
  | slot {name destination targets rest} (checked : SlotTranslation scope name destination)
      (tail : ParallelTargets scope targets rest) : ParallelTargets scope (.name name :: targets) (.slot destination :: rest)
  | global {name targets rest} (declared : scope.access name = some .declaredGlobal)
      (tail : ParallelTargets scope targets rest) : ParallelTargets scope (.name name :: targets) (.global name :: rest)

def parallelTargets (scope : Scope) (allowGlobals : Bool) : (targets : List Source.Target) →
    Except Error {destinations // ParallelTargets scope targets destinations}
  | [] => .ok ⟨[], .nil⟩
  | .name name :: rest => do
    let tail ← parallelTargets scope allowGlobals rest
    if declared : allowGlobals = true ∧ scope.access name = some .declaredGlobal then
      return ⟨.global name :: tail.val, .global declared.2 tail.property⟩
    else
      let target ← lowerSlot scope name
      return ⟨.slot target.val :: tail.val, .slot target.property tail.property⟩
  | _ => .error .bodyShape

inductive ParallelAssignment (scope : Scope) : Source.Stmt → FinallyStep (frameLayout scope) → Prop where
  | display {targets values destinations inputs}
      (bounded : targets.length ≤ 8 ∧ values.length ≤ 8)
      (places : ParallelTargets scope targets destinations)
      (sources : TupleItemsTranslation scope values inputs) :
      ParallelAssignment scope (.assignTargets [.tuple targets] (.tuple values))
        (.parallel destinations (inputs.map Expr.parallelItem))

def parallelAssignment (scope : Scope) (allowGlobals : Bool) : (source : Source.Stmt) →
    Except Error {step // ParallelAssignment scope source step}
  | .assignTargets [.tuple targets] (.tuple values) => do
    if bounded : targets.length ≤ 8 ∧ values.length ≤ 8 then
      let places ← parallelTargets scope allowGlobals targets
      let inputs ← lowerTupleItems scope allowGlobals values
      return ⟨.parallel places.val (inputs.val.map Expr.parallelItem), .display bounded places.property inputs.property⟩
    else throw .bodyShape
  | _ => .error .bodyShape

/-- The compiler witness for the protected one-argument `next` expression.
The spelling is a shape restriction: both names still use lexical reads. -/
inductive ProtectedNext (scope : Scope) : Source.Expr → Expr (frameLayout scope) → Prop where
  | plain {name callee input} (function : TupleItemTranslation scope (.name "next") callee)
      (argument : TupleItemTranslation scope (.name name) input) :
      ProtectedNext scope (.call (.name "next") [.name name]) (.preparedNext callee input)
  | tagged {name callee input} (function : TupleItemTranslation scope (.name "next") callee)
      (argument : TupleItemTranslation scope (.name name) input) :
      ProtectedNext scope (.callWith (.name "next") [(.positional, .name name)]) (.preparedNext callee input)

def protectedNext (scope : Scope) (allowGlobals : Bool) : (source : Source.Expr) →
    Except Error {input // ProtectedNext scope source input}
  | .call (.name "next") [.name name] => do
    let function ← lowerNameRead scope allowGlobals "next"
    let argument ← lowerNameRead scope allowGlobals name
    return ⟨.preparedNext function.val argument.val, .plain function.property argument.property⟩
  | .callWith (.name "next") [(.positional, .name name)] => do
    let function ← lowerNameRead scope allowGlobals "next"
    let argument ← lowerNameRead scope allowGlobals name
    return ⟨.preparedNext function.val argument.val, .tagged function.property argument.property⟩
  | _ => .error .bodyShape

/-- Require a checked handler owned by this `while`. Look through branches
and cleanup regions, but do not use a nested loop as evidence. -/
def ownsBreakHandler {layout : Core.Closure.Layout} : List (FinallyStep layout) → Bool
  | [] => false
  | .breakOn .. :: _ => true
  | .branch _ yes no :: tail | .protect yes no :: tail =>
    ownsBreakHandler yes || ownsBreakHandler no || ownsBreakHandler tail
  | _ :: tail => ownsBreakHandler tail
termination_by steps => sizeOf steps

inductive FinallySuiteAt (scope : Scope) : Nat → List Source.Stmt → List (FinallyStep (frameLayout scope)) → Prop where
  | done {depth} : FinallySuiteAt scope depth [] []
  | step {depth statement rest actions next} (checked : TrySuite scope [statement] actions)
      (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (statement :: rest) (actions.map Core.Closure.Try.Finally.Step.action ++ next)
  | globalStore {depth statement name source rest value next} (assignment : Assignment statement name source)
      (declared : scope.access name = some .declaredGlobal) (translated : ExprTranslation scope source value)
      (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (statement :: rest) (.storeGlobal name value :: next)
  | parallel {depth statement step rest next} (checked : ParallelAssignment scope statement step)
      (tail : FinallySuiteAt scope depth rest next) : FinallySuiteAt scope depth (statement :: rest) (step :: next)
  | storeNone {depth name slot rest next} (target : SlotTranslation scope name slot)
      (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.assignTargets [.name name] .none_ :: rest) (.action (.store slot .none) :: next)
  | augment {depth name op source slot operation value rest next} (target : SlotTranslation scope name slot)
      (checked : linkedAugment? op = some operation) (argument : TupleIndexKey scope source value)
      (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.augAssign name op source :: rest)
        (.action (.store slot (.augmentName operation (.read slot) value)) :: next)
  | ret {depth source rest value} (read : ExprTranslation scope source value) (dead : rest.all deadAssertion = true) :
      FinallySuiteAt scope depth (.return_ (some source) :: rest) [.ret value]
  | retNone {depth rest} (dead : rest.all deadAssertion = true) :
      FinallySuiteAt scope depth (.return_ none :: rest) [.ret .none]
  | branch {depth source body otherwise rest test yes no next}
      (checked : BranchTest scope source test) (first : FinallySuiteAt scope depth body yes)
      (second : FinallySuiteAt scope depth otherwise no) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.if_ source body otherwise :: rest) (.branch test yes no :: next)
  | each {depth name source body otherwise rest slot value fresh items exhausted next}
      (bounded : depth < 2) (target : SlotTranslation scope name slot) (read : ForSource scope source value fresh)
      (iteration : FinallySuiteAt scope (depth + 1) body items)
      (normal : FinallySuiteAt scope depth otherwise exhausted) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.for_ (.name name) source body otherwise :: rest)
        (.each slot value fresh items exhausted :: next)
  | while_ {depth source body otherwise rest test first last next} (bounded : depth < 2)
      (condition : BranchTest scope source test) (yes : FinallySuiteAt scope (depth+1) body first)
      (owned : ownsBreakHandler first = true)
      (no : FinallySuiteAt scope depth otherwise last) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.while_ source body otherwise :: rest) (.while_ test first last :: next)
  | breakOn {depth name source filter rest destination value test next} (live : 0 < depth)
      (target : SlotTranslation scope name destination) (input : ProtectedNext scope source value)
      (read : ExprTranslation scope (.name filter) test) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth
        (.try_ [.assignTargets [.name name] source] [⟨some (.name filter), none, [.break_]⟩] [] [] :: rest)
        (.breakOn destination value test :: next)
  | protect {depth body cleanup rest first final next} (live : 0 < depth) (nonempty : cleanup.isEmpty = false)
      (checked : FinallySuiteAt scope depth body first) (always : FinallySuiteAt scope depth cleanup final)
      (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.try_ body [] [] cleanup :: rest) (.protect first final :: next)
  | break_ {depth rest next} (live : 0 < depth) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.break_ :: rest) (.break_ :: next)
  | continue_ {depth rest next} (live : 0 < depth) (tail : FinallySuiteAt scope depth rest next) :
      FinallySuiteAt scope depth (.continue_ :: rest) (.continue_ :: next)

abbrev FinallySuite (scope : Scope) := FinallySuiteAt scope 0

def finallySuiteAt (scope : Scope) (allowGlobals : Bool) (depth : Nat) :
    (source : List Source.Stmt) → Except Error {actions // FinallySuiteAt scope depth source actions}
  | [] => .ok ⟨[], .done⟩
  | .return_ (some source) :: rest => do
    let value ← lowerExprWith scope allowGlobals source
    if dead : rest.all deadAssertion = true then
      return ⟨[.ret value.val], .ret value.property dead⟩
    else throw .bodyShape
  | .return_ none :: rest =>
    if dead : rest.all deadAssertion = true then .ok ⟨[.ret .none], .retNone dead⟩ else .error .bodyShape
  | .break_ :: rest => do
    if live : 0 < depth then
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.break_ :: tail.val, .break_ live tail.property⟩
    else throw .bodyShape
  | .continue_ :: rest => do
    if live : 0 < depth then
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.continue_ :: tail.val, .continue_ live tail.property⟩
    else throw .bodyShape
  | .if_ source body otherwise :: rest => do
    let test ← branchTest scope allowGlobals source
    let yes ← finallySuiteAt scope allowGlobals depth body
    let no ← finallySuiteAt scope allowGlobals depth otherwise
    let tail ← finallySuiteAt scope allowGlobals depth rest
    return ⟨.branch test.val yes.val no.val :: tail.val,
      .branch test.property yes.property no.property tail.property⟩
  | .for_ (.name name) source body otherwise :: rest => do
    if bounded : depth < 2 then
      let target ← lowerSlot scope name
      let input ← forSource scope allowGlobals source
      let code ← finallySuiteAt scope allowGlobals (depth+1) body
      let exhausted ← finallySuiteAt scope allowGlobals depth otherwise
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.each target.val input.val.1 input.val.2 code.val exhausted.val :: tail.val,
        .each bounded target.property input.property code.property exhausted.property tail.property⟩
    else throw .bodyShape
  | .while_ source body otherwise :: rest => do
    if bounded : depth < 2 then
      let test ← branchTest scope allowGlobals source
      let code ← finallySuiteAt scope allowGlobals (depth+1) body
      if owned : ownsBreakHandler code.val = true then
        let exhausted ← finallySuiteAt scope allowGlobals depth otherwise
        let tail ← finallySuiteAt scope allowGlobals depth rest
        return ⟨.while_ test.val code.val exhausted.val :: tail.val,
          .while_ bounded test.property code.property owned exhausted.property tail.property⟩
      else throw .bodyShape
    else throw .bodyShape
  | .try_ [.assignTargets [.name name] source] [⟨some (.name filter), none, [.break_]⟩] [] [] :: rest => do
    if live : 0 < depth then
      let destination ← lowerSlot scope name
      let value ← protectedNext scope allowGlobals source
      let test ← lowerExprWith scope allowGlobals (.name filter)
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.breakOn destination.val value.val test.val :: tail.val,
        .breakOn live destination.property value.property test.property tail.property⟩
    else throw .bodyShape
  | .try_ body [] [] cleanup :: rest => do
    if checked : 0 < depth ∧ cleanup.isEmpty = false then
      let first ← finallySuiteAt scope allowGlobals depth body
      let final ← finallySuiteAt scope allowGlobals depth cleanup
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.protect first.val final.val :: tail.val,
        .protect checked.1 checked.2 first.property final.property tail.property⟩
    else throw .bodyShape
  | .assignTargets [.tuple targets] (.tuple values) :: rest => do
    let checked ← parallelAssignment scope allowGlobals (.assignTargets [.tuple targets] (.tuple values))
    let tail ← finallySuiteAt scope allowGlobals depth rest
    return ⟨checked.val :: tail.val, .parallel checked.property tail.property⟩
  | .assignTargets [.name name] .none_ :: rest => do
    let target ← lowerSlot scope name
    let tail ← finallySuiteAt scope allowGlobals depth rest
    return ⟨.action (.store target.val .none) :: tail.val, .storeNone target.property tail.property⟩
  | .augAssign name op source :: rest => do
    let target ← lowerSlot scope name
    match checked : linkedAugment? op with
    | none => throw .bodyShape
    | some operation =>
      let value ← lowerTupleIndexKey scope allowGlobals source
      let tail ← finallySuiteAt scope allowGlobals depth rest
      return ⟨.action (.store target.val (.augmentName operation (.read target.val) value.val)) :: tail.val,
        .augment target.property checked value.property tail.property⟩
  | statement :: rest => do
    if let some ⟨(name, source), assignment⟩ := assignment? statement then
      if declared : allowGlobals = true ∧ scope.access name = some .declaredGlobal then
        let value ← lowerExprWith scope allowGlobals source
        let tail ← finallySuiteAt scope allowGlobals depth rest
        return ⟨.storeGlobal name value.val :: tail.val, .globalStore assignment declared.2 value.property tail.property⟩
    let checked ← trySuite scope allowGlobals [statement]
    let tail ← finallySuiteAt scope allowGlobals depth rest
    return ⟨checked.val.map Core.Closure.Try.Finally.Step.action ++ tail.val, .step checked.property tail.property⟩
termination_by source => sizeOf source

def finallySuite (scope : Scope) (allowGlobals : Bool) := finallySuiteAt scope allowGlobals 0

/-- The cursor fallback is needed only for the witnessed `else` with a
return. Ordinary straight-line handlers keep their existing lowering. -/
def returnsInElse (suite : List Source.Stmt) : Bool :=
  suite.any fun | .return_ _ => true | _ => false

inductive Translation : (tree : ScopeTree) → Nat → List Source.Stmt →
    Code (frameLayout tree.scope) → Prop where
  | ret {tree index source target rest} (ordinary : tree.scope.context.containsYield = false)
      (complete : index = tree.children.length) (unreachable : rest.all deadAssertion = true)
      (value : ExprTranslation tree.scope source target) :
      Translation tree index (.return_ (some source) :: rest) (.ret target)
  | fallthrough {tree index} (ordinary : tree.scope.context.containsYield = false)
      (complete : index = tree.children.length) :
      Translation tree index [] (.ret .none)
  | assignGlobal {tree index statement name source rest target next}
      (assignment : Assignment statement name source)
      (destination : tree.scope.access name = some .declaredGlobal)
      (value : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.assignGlobal name target next)
  | assign {tree index statement name source rest slot target next}
      (assignment : Assignment statement name source) (destination : SlotTranslation tree.scope name slot)
      (value : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.assign slot target next)
  | augmentSlot {tree index name operator source rest slot rhs op next}
      (operation : linkedAugment? operator = some op)
      (destination : SlotTranslation tree.scope name slot)
      (right : TupleIndexKey tree.scope source rhs) (tail : Translation tree index rest next) :
      Translation tree index (.augAssign name operator source :: rest)
        (.assign slot (.augmentName op (.read slot) rhs) next)
  | augmentGlobal {tree index name operator source rest rhs op next}
      (operation : linkedAugment? operator = some op)
      (destination : tree.scope.access name = some .declaredGlobal)
      (right : TupleIndexKey tree.scope source rhs) (tail : Translation tree index rest next) :
      Translation tree index (.augAssign name operator source :: rest)
        (.assignGlobal name (.augmentName op (.global name) rhs) next)
  | assert {tree index source target rest next}
      (test : ExprTranslation tree.scope source target) (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assert target next)
  | assertCallEqual {tree index source name callee expected rest next}
      (shape : callEquality? source = some (name, expected))
      (notFormal : tree.scope.context.parameters.contains name = false)
      (read : ExprTranslation tree.scope (.name name) callee)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assertCallEqual callee expected next)
  | assertConjunction {tree index first second comparisons checks rest next}
      (bounded : comparisons.length ≤ 1)
      (test : ChecksConjuncts tree.scope (first :: second :: comparisons) checks)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.booleanOp .and_ (first :: second :: comparisons)) none :: rest)
        (emitConjuncts checks next)
  | assertIntegerMessage {tree index source tests message operand rest next}
      (bounded : (integerAssertionTests source).length ≤ 3)
      (checked : AssertionTests tree.scope (integerAssertionTests source) tests)
      (profile : integerAssertionMessage message = true)
      (payload : ExprTranslation tree.scope message operand)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source (some message) :: rest)
        (.tryExcept ⟨[.assertIntegerMessage tests operand], [], []⟩ next)
  | assertTupleMessage {tree index source tests items members rest next}
      (profile : identityTupleTests source = true)
      (messageBound : 0 < items.length ∧ items.length ≤ 3)
      (checked : AssertionTests tree.scope (integerAssertionTests source) tests)
      (payload : TupleItemsTranslation tree.scope items members)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source (some (.tuple items)) :: rest)
        (.tryExcept ⟨[.assertConjunction tests (.assertionTuple members)], [], []⟩ next)
  | assertBoolean {tree index value rest next} (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.boolean value) none :: rest) (.assert (.boolean value) next)
  | assertEqInt {tree index name left right rest next}
      (read : ExprTranslation tree.scope (.name name) left)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.comparison (.name name) [(.eq, .integer right)]) none :: rest)
        (.assert (.eqInt left right) next)
  | assertGreaterInt {tree index name left threshold rest next}
      (read : TupleItemTranslation tree.scope (.name name) left)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.comparison (.name name) [(.gt, .integer threshold)]) none :: rest)
        (.assert (.greaterInt left threshold) next)
  | assertEqText {tree index name points rest left right next}
      (translated : ExprTranslation tree.scope (.name name) left)
      (decoded : Core.Text.ofPoints? points = some right)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ (.comparison (.name name) [(.eq, .text points)]) none :: rest)
        (.assert (.eqText left right) next)
  | assertFreeVars {tree index source name function member expected rest next}
      (shape : FreeVarsTest source name member expected)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest)
        (.assertFreeVars function member expected next)
  | assertCellVars {tree index source name function member rest next}
      (shape : CellVarsTest source name member)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assertCellVars function member next)
  | assertCodeNames {tree index source name function member rest next}
      (shape : CodeNamesTest source name member)
      (read : ExprTranslation tree.scope (.name name) function)
      (tail : Translation tree index rest next) :
      Translation tree index (.assert_ source none :: rest) (.assertCodeNames function member next)
  | discardCall {tree index source callee arguments rest next}
      (shape : isNamedCall source = true)
      (prepared : ExprTranslation tree.scope source (.call callee arguments))
      (tail : Translation tree index rest next) :
      Translation tree index (.expression source :: rest) (.discardCall callee arguments next)
  | append {tree index source value rest next} (checked : Append tree.scope source value)
      (tail : Translation tree index rest next) :
      Translation tree index (.expression source :: rest) (.tryExcept ⟨[.discard value], [], []⟩ next)
  | tryExcept {tree index body handlers otherwise first arms normal rest next}
      (hasHandlers : handlers.isEmpty = false)
      (protectedSuite : TrySuite tree.scope body first) (checkedHandlers : TryHandlers tree.scope handlers arms)
      (normalSuite : TrySuite tree.scope otherwise normal) (tail : Translation tree index rest next) :
      Translation tree index (.try_ body handlers otherwise [] :: rest) (.tryExcept ⟨first, arms, normal⟩ next)
  | parallel {tree index statement step rest next} (checked : ParallelAssignment tree.scope statement step)
      (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.tryFinally [step] [] next)
  | forLoop {tree index target source body otherwise first rest next}
      (checked : FinallySuite tree.scope [.for_ target source body otherwise] first)
      (tail : Translation tree index rest next) :
      Translation tree index (.for_ target source body otherwise :: rest) (.tryFinally first [] next)
  | whileLoop {tree index source body otherwise rest first next}
      (loop : FinallySuite tree.scope [.while_ source body otherwise] first)
      (tail : Translation tree index rest next) :
      Translation tree index (.while_ source body otherwise :: rest) (.tryFinally first [] next)
  | tryFinally {tree index body cleanup first final rest next}
      (hasCleanup : cleanup.isEmpty = false) (protectedSuite : FinallySuite tree.scope body first)
      (cleanupSuite : FinallySuite tree.scope cleanup final) (tail : Translation tree index rest next) :
      Translation tree index (.try_ body [] [] cleanup :: rest) (.tryFinally first final next)
  | tryBareElse {tree index body handler otherwise first arm normal rest next}
      (returns : returnsInElse otherwise = true) (protectedSuite : FinallySuite tree.scope body first)
      (handlerSuite : FinallySuite tree.scope handler arm) (elseSuite : FinallySuite tree.scope otherwise normal)
      (tail : Translation tree index rest next) :
      Translation tree index (.try_ body [⟨none, none, handler⟩] otherwise [] :: rest)
        (.tryBareElse first arm normal next)
  | tryClass {tree index name bases classBody firstLine body handlers otherwise first arms normal
      rest child destination classPlan next allowGlobals}
      (hasHandlers : handlers.isEmpty = false)
      (found : tree.children[index]? = some child) (emptyChildren : child.children = [])
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (slot : SlotTranslation tree.scope name (.local destination))
      (checked : fixedClassPlan? tree.scope child.scope allowGlobals name bases classBody = some classPlan)
      (protectedSuffix : TrySuite tree.scope body first) (checkedHandlers : TryHandlers tree.scope handlers arms)
      (normalSuite : TrySuite tree.scope otherwise normal) (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.try_ (.classDef name bases classBody [] [] firstLine :: body)
        handlers otherwise [] :: rest) (.tryClass destination classPlan ⟨first, arms, normal⟩ next)
  | tryCall {tree index source callee body handlers otherwise first arms normal rest next}
      (hasHandlers : handlers.isEmpty = false)
      (prepared : ExprTranslation tree.scope source (.call callee []))
      (protectedSuite : TrySuite tree.scope body first) (checkedHandlers : TryHandlers tree.scope handlers arms)
      (normalSuite : TrySuite tree.scope otherwise normal) (tail : Translation tree index rest next) :
      Translation tree index (.try_ (.expression source :: body) handlers otherwise [] :: rest)
        (.tryCall callee ⟨first, arms, normal⟩ next)
  | pass {tree index rest next} (tail : Translation tree index rest next) :
      Translation tree index (.pass :: rest) next
  | nonlocal {tree index names rest next} (tail : Translation tree index rest next) :
      Translation tree index (.nonlocalDecl names :: rest) next
  | global {tree index names rest next} (tail : Translation tree index rest next) :
      Translation tree index (.globalDecl names :: rest) next
  | closure {tree index name declaration body rest slot child parameters code next}
      (found : tree.children[index]? = some child)
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (kind : child.scope.context.kind = .function)
      (destination : SlotTranslation tree.scope name slot)
      (fixedPosition : declaration.all fixed = true)
      (parameterOrder : parameters.slots.map (parameterName child.scope) = declaration.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope child.scope.captures)
      (translated : Translation child 0 body code) (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.functionDef name declaration body [] none :: rest)
        (.closure slot (tree.scope.context.path ++ [index]) (frameLayout child.scope) parameters
          (captureOperands captures) code next)

  | mutate {tree index statement rest mutation next allowGlobals}
      (checked : mutation? tree.scope allowGlobals statement = some mutation)
      (tail : Translation tree index rest next) :
      Translation tree index (statement :: rest) (.mutate mutation next)
  | defineClassMethod {tree index name bases body firstLine rest child method slot plan after parameters code next allowGlobals}
      (found : tree.children[index]? = some child)
      (methodChild : child.children = [method])
      (definition : ClassMethodSource body)
      (methodPath : method.scope.context.path = tree.scope.context.path ++ [index, 0])
      (methodKind : method.scope.context.kind = .function)
      (destination : SlotTranslation tree.scope name slot)
      (checked : methodPlan? tree.scope child.scope allowGlobals name bases definition = some (plan, after))
      (profile : definition.parameters.all fixed = true)
      (order : parameters.slots.map (parameterName method.scope) = definition.parameters.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope method.scope.captures)
      (inner : Translation method 0 definition.body code) (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.classDef name bases body [] [] firstLine :: rest)
        (.defineClassMethod slot plan after definition.name method.scope.context.path (frameLayout method.scope)
          parameters (captureOperands captures) code next)
  | defineClass {tree index name bases body firstLine rest child slot plan next allowGlobals}
      (found : tree.children[index]? = some child) (emptyChildren : child.children = [])
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (destination : SlotTranslation tree.scope name slot)
      (checked : classPlan? tree.scope child.scope allowGlobals name bases body = some plan)
      (tail : Translation tree (index + 1) rest next) :
      Translation tree index (.classDef name bases body [] [] firstLine :: rest) (.defineClass slot plan next)

  | returnLambda {tree index source declaration body child parameters code arguments}
      (shape : TerminalLambda tree.scope source declaration body arguments)
      (ordinary : tree.scope.context.containsYield = false) (complete : index + 1 = tree.children.length)
      (found : tree.children[index]? = some child)
      (path : child.scope.context.path = tree.scope.context.path ++ [index])
      (kind : child.scope.context.kind = .function)
      (fixedPosition : declaration.all fixed = true)
      (parameterOrder : parameters.slots.map (parameterName child.scope) = declaration.map Source.Parameter.name)
      (captures : Source.Closure.Layout tree.scope child.scope.captures)
      (translated : Translation child 0 [.return_ (some body)] code) :
      Translation tree index [.return_ (some source)]
        (.returnClosure (tree.scope.context.path ++ [index]) (frameLayout child.scope)
          parameters (captureOperands captures) code arguments)

private def lowerOrdinaryBody (tree : ScopeTree) (allowGlobals : Bool)
    (ordinary : tree.scope.context.containsYield = false) (childIndex : Nat) :
    (body : List Source.Stmt) →
    Except Error {target // Translation tree childIndex body target}
  | .assignTargets [.tuple targets] (.tuple values) :: rest => do
    let checked ← parallelAssignment tree.scope allowGlobals (.assignTargets [.tuple targets] (.tuple values))
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.tryFinally [checked.val] [] tail.val, .parallel checked.property tail.property⟩
  | .for_ target source body otherwise :: rest => do
    let first ← finallySuite tree.scope allowGlobals [.for_ target source body otherwise]
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.tryFinally first.val [] tail.val, .forLoop first.property tail.property⟩
  | .while_ source body otherwise :: rest => do
    let .ok first := finallySuite tree.scope allowGlobals [.while_ source body otherwise] | throw .bodyShape
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.tryFinally first.val [] tail.val, .whileLoop first.property tail.property⟩
  | [.return_ (some value)] => do
    if let some terminal := terminalLambda? tree.scope allowGlobals value then
      let ⟨(declaration, body, arguments), shape⟩ ← terminal
      unless declaration.all fixed do throw .parameterProfile
      let path := tree.scope.context.path ++ [childIndex]
      match found : tree.children[childIndex]? with
      | none => throw (.scopeTree path)
      | some child =>
        if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
          if complete : childIndex + 1 = tree.children.length then
            let childOrdinary ← if clear : child.scope.context.containsYield = false then
              pure (PLift.up clear)
            else throw (.unsupportedGenerator path)
            let slots ← checkParameters child.scope declaration
            let some captures := Source.Closure.layout? tree.scope child.scope.captures
              | throw (.captureLayout path)
            let code ← lowerOrdinaryBody child allowGlobals childOrdinary.down 0 [.return_ (some body)]
            return ⟨.returnClosure path (frameLayout child.scope) slots.val (captureOperands captures) code.val arguments,
              .returnLambda shape ordinary complete found scopeMatches.1 scopeMatches.2
                slots.property.1 slots.property.2 captures code.property⟩
          else throw (.scopeTree path)
        else throw (.scopeTree path)
    else if complete : childIndex = tree.children.length then
      let target ← lowerReturnExpr tree.scope allowGlobals value
      return ⟨.ret target.val, .ret ordinary complete rfl target.property⟩
    else throw (.scopeTree tree.scope.context.path)
  | .return_ (some value) :: rest => do
    -- The scope tree still accounts for the entire source, including dead reads.
    if complete : childIndex = tree.children.length then
      if unreachable : rest.all deadAssertion = true then
        let target ← lowerReturnExpr tree.scope allowGlobals value
        return ⟨.ret target.val, .ret ordinary complete unreachable target.property⟩
      else throw .bodyShape
    else throw (.scopeTree tree.scope.context.path)
  | .assert_ source (some (.tuple items)) :: rest => do
    if profile : identityTupleTests source = true then
      if messageBound : 0 < items.length ∧ items.length ≤ 3 then
        let tests ← assertionTests tree.scope allowGlobals (integerAssertionTests source)
        let payload ← lowerTupleItems tree.scope allowGlobals items
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.tryExcept ⟨[.assertConjunction tests.val (.assertionTuple payload.val)], [], []⟩ tail.val,
          .assertTupleMessage profile messageBound tests.property payload.property tail.property⟩
      else throw .bodyShape
    else throw .expressionShape
  | .assert_ source (some message) :: rest => do
    if bounded : (integerAssertionTests source).length ≤ 3 then
      if profile : integerAssertionMessage message = true then
        let tests ← assertionTests tree.scope allowGlobals (integerAssertionTests source)
        let payload ← lowerExprWith tree.scope allowGlobals message
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.tryExcept ⟨[.assertIntegerMessage tests.val payload.val], [], []⟩ tail.val,
          .assertIntegerMessage bounded tests.property profile payload.property tail.property⟩
      else throw .bodyShape
    else throw .expressionShape
  | .assert_ (.boolean value) none :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.assert (.boolean value) tail.val, .assertBoolean tail.property⟩
  | .assert_ (.comparison (.name name) [(.eq, .integer right)]) none :: rest => do
    let left ← lowerExprWith tree.scope allowGlobals (.name name)
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.assert (.eqInt left.val right) tail.val, .assertEqInt left.property tail.property⟩
  | .assert_ (.comparison (.name name) [(.gt, .integer threshold)]) none :: rest => do
    let left ← lowerNameRead tree.scope allowGlobals name
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨.assert (.greaterInt left.val threshold) tail.val,
      .assertGreaterInt left.property tail.property⟩
  | .assert_ (.comparison (.name name) [(.eq, .text points)]) none :: rest => do
    let left ← lowerExprWith tree.scope allowGlobals (.name name)
    match decoded : Core.Text.ofPoints? points with
    | none => throw .expressionShape
    | some right =>
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assert (.eqText left.val right) tail.val, .assertEqText left.property decoded tail.property⟩
  | .assert_ (.booleanOp .and_ (first :: second :: comparisons)) none :: rest => do
    if bounded : comparisons.length ≤ 1 then
      let checked ← checkConjuncts tree.scope allowGlobals (first :: second :: comparisons)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨emitConjuncts checked.val tail.val, .assertConjunction bounded checked.property tail.property⟩
    else throw .expressionShape
  | .assert_ test none :: rest => do
    if shape : (callEquality? test).isSome then
      let pair := (callEquality? test).get shape
      -- Calls through dynamically supplied formals stay outside this profile.
      if notFormal : tree.scope.context.parameters.contains pair.1 = false then
        let callee ← lowerExprWith tree.scope allowGlobals (.name pair.1)
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.assertCallEqual callee.val pair.2 tail.val,
          .assertCallEqual (Option.some_get shape).symm notFormal callee.property tail.property⟩
      else throw .expressionShape
    else if let some ⟨(function, name, expected), shape⟩ := freeVarsTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertFreeVars read.val name expected tail.val,
        .assertFreeVars shape read.property tail.property⟩
    else if let some ⟨(function, name), shape⟩ := cellVarsTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertCellVars read.val name tail.val, .assertCellVars shape read.property tail.property⟩
    else if let some ⟨(function, name), shape⟩ := codeNamesTest? test then
      let read ← lowerExprWith tree.scope allowGlobals (.name function)
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assertCodeNames read.val name tail.val, .assertCodeNames shape read.property tail.property⟩
    else
      let target ← lowerExprWith tree.scope allowGlobals test
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.assert target.val tail.val, .assert target.property tail.property⟩
  | .expression source :: rest => do
    if let .ok checked := lowerAppend tree.scope allowGlobals source then
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.tryExcept ⟨[.discard checked.val], [], []⟩ tail.val, .append checked.property tail.property⟩
    else if named : isNamedCall source = true then
      let ⟨.call callee arguments, prepared⟩ ← lowerExprWith tree.scope allowGlobals source
        | throw .bodyShape
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.discardCall callee arguments tail.val, .discardCall named prepared tail.property⟩
    else throw .bodyShape
  | .try_ (.classDef name bases classBody [] [] _ :: body) handlers otherwise [] :: rest => do
    unless fixedClassHeader bases do throw .protectedClassBaseProfile
    let path := tree.scope.context.path ++ [childIndex]
    if hasHandlers : handlers.isEmpty = false then
      match found : tree.children[childIndex]? with
      | none => throw (.scopeTree path)
      | some child =>
        if located : child.children = [] ∧ child.scope.context.path = path then
          let ⟨.local destination, slot⟩ ← lowerSlot tree.scope name | throw .bodyShape
          match checked : fixedClassPlan? tree.scope child.scope allowGlobals name bases classBody with
          | none => throw .bodyShape
          | some plan =>
            let first ← trySuite tree.scope allowGlobals body
            let arms ← tryHandlers tree.scope allowGlobals handlers
            let normal ← trySuite tree.scope allowGlobals otherwise
            let tail ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
            return ⟨.tryClass destination plan ⟨first.val, arms.val, normal.val⟩ tail.val,
              .tryClass hasHandlers found located.1 located.2 slot checked first.property arms.property
                normal.property tail.property⟩
        else throw .bodyShape
    else throw .bodyShape
  | .try_ (.expression source :: body) handlers otherwise [] :: rest => do
    if hasHandlers : handlers.isEmpty = false then
      if let .ok append := lowerAppend tree.scope allowGlobals source then
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        let body ← trySuite tree.scope allowGlobals body
        let arms ← tryHandlers tree.scope allowGlobals handlers
        let normal ← trySuite tree.scope allowGlobals otherwise
        return ⟨.tryExcept ⟨.discard append.val :: body.val, arms.val, normal.val⟩ tail.val,
          .tryExcept hasHandlers (.append append.property body.property) arms.property normal.property tail.property⟩
      else
        let ⟨.call callee [], prepared⟩ ← lowerExprWith tree.scope allowGlobals source | throw .bodyShape
        let first ← trySuite tree.scope allowGlobals body
        let arms ← tryHandlers tree.scope allowGlobals handlers
        let normal ← trySuite tree.scope allowGlobals otherwise
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.tryCall callee ⟨first.val, arms.val, normal.val⟩ tail.val,
          .tryCall hasHandlers prepared first.property arms.property normal.property tail.property⟩
    else throw .bodyShape
  | .try_ body handlers otherwise [] :: rest => do
    match caught : handlers with
    | [⟨none, none, handler⟩] =>
      if returns : returnsInElse otherwise = true then
        let first ← finallySuite tree.scope allowGlobals body
        let arm ← finallySuite tree.scope allowGlobals handler
        let normal ← finallySuite tree.scope allowGlobals otherwise
        let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.tryBareElse first.val arm.val normal.val tail.val,
          caught.symm ▸ .tryBareElse returns first.property arm.property normal.property tail.property⟩
    | _ => pure ()
    if hasHandlers : handlers.isEmpty = false then
      let first ← trySuite tree.scope allowGlobals body
      let arms ← tryHandlers tree.scope allowGlobals handlers
      let normal ← trySuite tree.scope allowGlobals otherwise
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.tryExcept ⟨first.val, arms.val, normal.val⟩ tail.val,
        .tryExcept hasHandlers first.property arms.property normal.property tail.property⟩
    else throw .bodyShape
  | .try_ body [] [] cleanup :: rest => do
    if hasCleanup : cleanup.isEmpty = false then
      let first ← finallySuite tree.scope allowGlobals body
      let final ← finallySuite tree.scope allowGlobals cleanup
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.tryFinally first.val final.val tail.val, .tryFinally hasCleanup first.property final.property tail.property⟩
    else throw .bodyShape
  | .pass :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .pass tail.property⟩
  | .nonlocalDecl _ :: rest => do
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .nonlocal tail.property⟩
  | .globalDecl _ :: rest => do
    unless allowGlobals do throw .bodyShape
    let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
    return ⟨tail.val, .global tail.property⟩
  | .classDef name bases body [] [] _ :: rest => do
    let path := tree.scope.context.path ++ [childIndex]
    match found : tree.children[childIndex]? with
    | none => throw (.scopeTree path)
    | some child =>
      match children : child.children with
      | [] =>
        if located : child.scope.context.path = path then
          let destination ← lowerSlot tree.scope name
          match checked : classPlan? tree.scope child.scope allowGlobals name bases body with
          | none => throw .bodyShape
          | some plan =>
            let tail ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
            return ⟨.defineClass destination.val plan tail.val,
              .defineClass found children located destination.property checked tail.property⟩
        else throw .bodyShape
      | [method] =>
        let some definition := classMethod? body | throw .bodyShape
        if located : method.scope.context.path = tree.scope.context.path ++ [childIndex, 0] ∧
            method.scope.context.kind = .function then
          let clear ← if checked : method.scope.context.containsYield = false then pure (PLift.up checked)
            else throw (.unsupportedGenerator method.scope.context.path)
          let destination ← lowerSlot tree.scope name
          let parameters ← checkParameters method.scope definition.parameters
          let some captures := Source.Closure.layout? tree.scope method.scope.captures
            | throw (.captureLayout method.scope.context.path)
          match checked : methodPlan? tree.scope child.scope allowGlobals name bases definition with
          | none => throw .bodyShape
          | some (plan, after) =>
            let code ← lowerOrdinaryBody method allowGlobals clear.down 0 definition.body
            let tail ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
            return ⟨.defineClassMethod destination.val plan after definition.name method.scope.context.path
              (frameLayout method.scope) parameters.val (captureOperands captures) code.val tail.val,
              .defineClassMethod found children definition located.1 located.2 destination.property checked
                parameters.property.1 parameters.property.2 captures code.property tail.property⟩
        else throw .bodyShape
      | _ => throw .bodyShape
  | .functionDef name declaration body [] none :: rest => do
    let path := tree.scope.context.path ++ [childIndex]
    match found : tree.children[childIndex]? with
    | none => throw (.scopeTree path)
    | some child =>
      if scopeMatches : child.scope.context.path = path ∧ child.scope.context.kind = .function then
        let childOrdinary ← if clear : child.scope.context.containsYield = false then
          pure (PLift.up clear)
        else throw (.unsupportedGenerator path)
        let destination ← lowerSlot tree.scope name
        let parameterSlots ← checkParameters child.scope declaration
        let some captures := Source.Closure.layout? tree.scope child.scope.captures | throw (.captureLayout path)
        let code ← lowerOrdinaryBody child allowGlobals childOrdinary.down 0 body
        let next ← lowerOrdinaryBody tree allowGlobals ordinary (childIndex + 1) rest
        return ⟨.closure destination.val path (frameLayout child.scope) parameterSlots.val
          (captureOperands captures) code.val next.val,
          .closure found scopeMatches.1 scopeMatches.2 destination.property parameterSlots.property.1
            parameterSlots.property.2 captures code.property next.property⟩
      else throw (.scopeTree path)
  | .augAssign name operator source :: rest => do
    match operation : linkedAugment? operator with
    | none => throw .bodyShape
    | some op =>
      let right ← lowerTupleIndexKey tree.scope allowGlobals source
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      if declared : allowGlobals = true ∧ tree.scope.access name = some .declaredGlobal then
        return ⟨.assignGlobal name (.augmentName op (.global name) right.val) tail.val,
          .augmentGlobal operation declared.2 right.property tail.property⟩
      else
        let destination ← lowerSlot tree.scope name
        return ⟨.assign destination.val (.augmentName op (.read destination.val) right.val) tail.val,
          .augmentSlot operation destination.property right.property tail.property⟩
  | statement :: rest => do
    match found : mutation? tree.scope allowGlobals statement with
    | some mutation =>
      let tail ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
      return ⟨.mutate mutation tail.val, .mutate found tail.property⟩
    | none =>
      let some ⟨(name, value), assignment⟩ := assignment? statement | throw .bodyShape
      if declared : allowGlobals = true ∧ tree.scope.access name = some .declaredGlobal then
        let target ← lowerExprWith tree.scope allowGlobals value
        let next ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.assignGlobal name target.val next.val,
          .assignGlobal assignment declared.2 target.property next.property⟩
      else
        let destination ← lowerSlot tree.scope name
        let target ← lowerExprWith tree.scope allowGlobals value
        let next ← lowerOrdinaryBody tree allowGlobals ordinary childIndex rest
        return ⟨.assign destination.val target.val next.val,
          .assign assignment destination.property target.property next.property⟩
  | [] =>
    if complete : childIndex = tree.children.length then
      .ok ⟨.ret .none, .fallthrough ordinary complete⟩
    else .error (.scopeTree tree.scope.context.path)
termination_by body => sizeOf body
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have smaller := shape.body_lt; omega | have smaller := definition.body_lt; omega

end

public def lowerBodyWith (tree : ScopeTree) (allowGlobals : Bool) (childIndex : Nat)
    (body : List Source.Stmt) : Except Error {target // Translation tree childIndex body target} :=
  if ordinary : tree.scope.context.containsYield = false then
    lowerOrdinaryBody tree allowGlobals ordinary childIndex body
  else .error (.unsupportedGenerator tree.scope.context.path)

/-- Compose a recognized attribute mutation with a certified lowered tail.
The dependent recognizer equality is transported at its definition site. -/
public theorem lowerBodyWith_assignAttribute_of_mutation
    (tree : ScopeTree) (allowGlobals : Bool) (index : Nat)
    (ordinary : tree.scope.context.containsYield = false)
    (name field : String) (source : Source.Expr) (rest : List Source.Stmt)
    (mutation : Class.Mutation (Expr (frameLayout tree.scope)))
    (tail : { code // Translation tree index rest code })
    (recognized : mutation? tree.scope allowGlobals
      (.assignTargets [.attribute (.name name) field] source) = some mutation)
    (loweredTail : lowerBodyWith tree allowGlobals index rest = .ok tail) :
    lowerBodyWith tree allowGlobals index
        (.assignTargets [.attribute (.name name) field] source :: rest) =
      .ok ⟨.mutate mutation tail.val, .mutate recognized tail.property⟩ := by
  simp only [lowerBodyWith, ordinary, dite_true] at loweredTail ⊢
  rw [lowerOrdinaryBody.eq_def]
  dsimp only []
  split
  next candidate found =>
    have same : candidate = mutation := Option.some.inj (found.symm.trans recognized)
    subst candidate
    simp only [loweredTail]
    rfl
  next found =>
    simp [recognized] at found

@[expose] public section

def lowerBody (tree : ScopeTree) := lowerBodyWith tree false

structure Compiled (source : Source.Module) where
  name : Name
  declaration : List Source.Parameter
  body : List Source.Stmt
  shape : source.body = [.functionDef name declaration body [] none]
  tree : ScopeTree
  moduleTree : ScopeTree
  analyzed : Source.analyze source = .ok moduleTree
  located : moduleTree.children = [tree]
  parameters : Parameters (frameLayout tree.scope)
  fixedPosition : declaration.all fixed = true
  parameterOrder : parameters.slots.map (parameterName tree.scope) = declaration.map Source.Parameter.name
  code : Code (frameLayout tree.scope)
  translated : Translation tree 0 body code

def Compiled.paths {source : Source.Module} (compiled : Compiled source) : List BlockPath :=
  compiled.tree.scope.context.path :: compiled.code.childPaths

def compile (source : Source.Module) : Except Error (Compiled source) :=
  match analyzed : Source.analyze source with
  | .error diagnostic => .error (.scope diagnostic)
  | .ok tree =>
    match shape : source.body, located : tree.children with
    | [.functionDef name declaration body [] none], [entry] => do
      let parameters ← checkParameters entry.scope declaration
      let code ← lowerBody entry 0 body
      return ⟨name, declaration, body, shape, entry, tree, analyzed, located, parameters.val,
        parameters.property.1, parameters.property.2, code.val, code.property⟩
    | _, _ => .error .moduleShape

end

end Silmaril.Languages.Python.Compile.Closure.Body
