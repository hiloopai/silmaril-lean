module

public import Silmaril.Languages.Python.Compile.Closure.Link.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! # Compile a Python closure program to the fixed-positional executor

Executor operands include the synthesized None result, integer literals,
Boolean assertion literals, name reads, and assertion tests comparing a name
to an integer literal. An assigned call makes its
destination explicit. A nested definition stores a closure using
its resolved code reference and ordered captures.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.Closure.Run

open Core.Closure
open Core.Closure.Dispatch (Entry)
open Core.Closure.Executor (Operand NameRead PreparedArgument State Event)

inductive NameReadTranslation {layout : Layout} : Body.Expr layout → NameRead layout → Prop where
  | slot (slot : Core.Closure.Slot layout) : NameReadTranslation (.read slot) (.slot slot)
  | global (name : Source.Name) : NameReadTranslation (.globalName name) (.global name)

def nameRead? {layout : Layout} : (source : Body.Expr layout) →
    Option {target // NameReadTranslation source target}
  | .read slot => some ⟨.slot slot, .slot slot⟩
  | .globalName name => some ⟨.global name, .global name⟩
  | _ => none

def tupleIndexOperand {layout : Layout} : Core.Closure.TupleItem layout → Operand layout
  | .literal item => .literal (Core.Closure.Value.ofTupleElement item)
  | .read slot => .read slot
  | .global name => .readGlobal name

def tuplePreparedArgument {layout : Layout} : TupleItem layout → PreparedArgument layout
  | .read slot => .name (.slot slot)
  | .global name => .name (.global name)
  | .literal value => .atom value

inductive OperandTranslation {layout : Layout} : Body.Expr layout → Operand layout → Prop where
  | none : OperandTranslation .none (.literal .none)
  | integer (value : Int) : OperandTranslation (.integer value) (.literal (.int value))
  | float64 (value : Silmaril.Numeric.Ieee754.F64.Finite) : OperandTranslation (.float64 value) (.literal (.float64 value))
  | text (value : Core.Text) : OperandTranslation (.text value) (.literal (.text value))
  | boolean (value : Bool) : OperandTranslation (.boolean value) (.literal (.bool value))
  | read (slot : Core.Closure.Slot layout) : OperandTranslation (.read slot) (.read slot)
  | tuple (items : List (Core.Closure.TupleItem layout)) : OperandTranslation (.tuple items) (.tuple items)
  | freshTuple (items : List (Core.Closure.TupleItem layout)) :
      OperandTranslation (.freshTuple items) (.trackedTuple items false)
  | dictionaryTuple (members : List (Core.Closure.Slot layout)) :
      OperandTranslation (.dictionaryTuple members) (.dictionaryTuple members)
  | assertionTuple (items : List (TupleItem layout)) :
      OperandTranslation (.assertionTuple items) (.assertionTuple items)
  | parallelItem (item : TupleItem layout) : OperandTranslation (.parallelItem item) (tupleIndexOperand item)
  | loopList (items : List Int) : OperandTranslation (.loopList items)
      (.flatListDisplay (items.map fun item => .literal (.int item)))
  | listDisplay (items : List Core.Module.TupleDispatch.Element) :
      OperandTranslation (.listDisplay items) (.flatListDisplay (items.map .literal))
  | preparedNextSlot (slot : Core.Closure.Slot layout) (input : TupleItem layout) :
      OperandTranslation (.preparedNext (.read slot) input) (.preparedCall (.slot slot) [tuplePreparedArgument input])
  | preparedNextGlobal (name : String) (input : TupleItem layout) :
      OperandTranslation (.preparedNext (.global name) input) (.preparedCall (.global name) [tuplePreparedArgument input])
  | greaterInt (value : TupleItem layout) (threshold : Int) :
      OperandTranslation (.greaterInt value threshold) (.greaterInt value threshold)
  | flatAppend (receiver argument : TupleItem layout) :
      OperandTranslation (.flatAppend receiver argument)
        (.flatListCall .append (tupleIndexOperand receiver) (tupleIndexOperand argument))
  | globalName (name : Source.Name) : OperandTranslation (.globalName name) (.readGlobal name)
  | readStockClass {source receiver} (read : NameReadTranslation source receiver) :
      OperandTranslation (.readStockClass source) (.readStockClass receiver)
  | classIs {source expected receiver target} (read : NameReadTranslation source receiver)
      (rhs : NameReadTranslation expected target) :
      OperandTranslation (.classIs source expected) (.classIs receiver target)
  | classValueIs {left right lhs rhs} (first : NameReadTranslation left lhs) (second : NameReadTranslation right rhs) :
      OperandTranslation (.classValueIs left right) (.classValueIs lhs rhs)
  | isNone {source read} (checked : NameReadTranslation source read) :
      OperandTranslation (.isNone source) (.isNone read)
  | instanceDictionary {source receiver} (read : NameReadTranslation source receiver) :
      OperandTranslation (.instanceDictionary source) (.instanceDictionary receiver)
  | readAttribute {source receiver field} (read : NameReadTranslation source receiver) :
      OperandTranslation (.readAttribute source field) (.readAttribute receiver field)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry) :
      OperandTranslation (.dictionaryDisplay entries) (.dictionaryDisplay entries)
  | explicitTypeNew {source cls name bases space receiver subtype typeName baseTuple namespaceArg}
      (r : NameReadTranslation source receiver) (m : NameReadTranslation cls subtype)
      (n : NameReadTranslation name typeName) (b : NameReadTranslation bases baseTuple)
      (s : NameReadTranslation space namespaceArg) :
      OperandTranslation (.explicitTypeNew source cls name bases space)
        (.explicitTypeNew ⟨receiver, subtype, typeName, baseTuple, namespaceArg⟩)
  | stockObjectNe {left right lhs rhs}
      (first : NameReadTranslation left lhs) (second : NameReadTranslation right rhs) :
      OperandTranslation (.stockObjectNe left right) (.stockObjectNe lhs rhs)
  | eqNames {left right lhs rhs} (first : NameReadTranslation left lhs) (second : NameReadTranslation right rhs) :
      OperandTranslation (.eqNames left right) (.stockEquality false lhs.operand rhs.operand)
  | eqTuple {source receiver items} (read : NameReadTranslation source receiver) :
      OperandTranslation (.eqTuple source items) (.stockEquality false receiver.operand (.tuple items))
  | eqDictionary {source receiver entries} (read : NameReadTranslation source receiver) :
      OperandTranslation (.eqDictionary source entries) (.stockEquality false receiver.operand (.dictionaryDisplay entries))
  | eqItemInt {source receiver key right} (read : NameReadTranslation source receiver) :
      OperandTranslation (.eqItemInt source key right)
        (.stockEquality false (.sequenceIndex receiver.operand (.literal (.text key))) (.literal (.int right)))
  | tupleIndex (receiver index : Core.Closure.TupleItem layout) :
      OperandTranslation (.tupleIndex receiver index) (.tupleIndex (tupleIndexOperand receiver) (tupleIndexOperand index))
  | eqTupleIndexInt (receiver index : Core.Closure.TupleItem layout) (right : Int) :
      OperandTranslation (.eqTupleIndexInt receiver index right) (.stockEquality false
        (.tupleIndex (tupleIndexOperand receiver) (tupleIndexOperand index)) (.literal (.int right)))
  | eqTupleLen {source argument callee actual right}
      (function : NameReadTranslation source callee) (value : NameReadTranslation argument actual) :
      OperandTranslation (.eqTupleLen source argument right)
        (.stockEquality false (.tupleLen callee actual) (.literal (.int right)))
  | dictLacks {source receiver key} (read : NameReadTranslation source receiver) :
      OperandTranslation (.dictLacks key source) (.dictionaryMembership true (.literal (.text key)) receiver.operand)
  | eqTextSlot (slot : Core.Closure.Slot layout) (right : Core.Text) :
      OperandTranslation (.eqText (.read slot) right) (.eqText (.slot slot) right)
  | eqTextGlobal (name : Source.Name) (right : Core.Text) :
      OperandTranslation (.eqText (.globalName name) right) (.eqText (.global name) right)
  | eqIntSlot (slot : Core.Closure.Slot layout) (right : Int) :
      OperandTranslation (.eqInt (.read slot) right) (.eqInt (.slot slot) right)
  | eqIntGlobal (name : Source.Name) (right : Int) :
      OperandTranslation (.eqInt (.globalName name) right) (.eqInt (.global name) right)

  | addInt {left right lhs rhs} (first : OperandTranslation left lhs) (second : OperandTranslation right rhs) :
      OperandTranslation (.add left right) (.addInt lhs rhs)
  | mulInt {left right lhs rhs} (first : OperandTranslation left lhs) (second : OperandTranslation right rhs) :
      OperandTranslation (.mul left right) (.binaryInt .mul lhs rhs)
  | augmentName (op : Core.Closure.IntegerAugment) (left right : Core.Closure.TupleItem layout) :
      OperandTranslation (.augmentName op left right) (.augmentName op left right)

def operand? {layout : Layout} : (source : Body.Expr layout) →
    Option {target // OperandTranslation source target}
  | .tuple items => some ⟨.tuple items, .tuple items⟩
  | .freshTuple items => some ⟨.trackedTuple items false, .freshTuple items⟩
  | .dictionaryTuple members => some ⟨.dictionaryTuple members, .dictionaryTuple members⟩
  | .assertionTuple items => some ⟨.assertionTuple items, .assertionTuple items⟩
  | .parallelItem item => some ⟨tupleIndexOperand item, .parallelItem item⟩
  | .loopList items => some ⟨.flatListDisplay (items.map fun item => .literal (.int item)), .loopList items⟩
  | .listDisplay items => some ⟨.flatListDisplay (items.map .literal), .listDisplay items⟩
  | .preparedNext (.read slot) input => some ⟨.preparedCall (.slot slot) [tuplePreparedArgument input], .preparedNextSlot slot input⟩
  | .preparedNext (.global name) input => some ⟨.preparedCall (.global name) [tuplePreparedArgument input], .preparedNextGlobal name input⟩
  | .greaterInt value threshold => some ⟨.greaterInt value threshold, .greaterInt value threshold⟩
  | .flatAppend receiver argument =>
    some ⟨.flatListCall .append (tupleIndexOperand receiver) (tupleIndexOperand argument), .flatAppend receiver argument⟩
  | .none => some ⟨.literal .none, .none⟩
  | .integer value => some ⟨.literal (.int value), .integer value⟩
  | .float64 value => some ⟨.literal (.float64 value), .float64 value⟩
  | .text value => some ⟨.literal (.text value), .text value⟩
  | .boolean value => some ⟨.literal (.bool value), .boolean value⟩
  | .read slot => some ⟨.read slot, .read slot⟩
  | .globalName name => some ⟨.readGlobal name, .globalName name⟩
  | .readStockClass source =>
    (nameRead? source).map fun receiver => ⟨.readStockClass receiver.val, .readStockClass receiver.property⟩
  | .classIs source expected => do
    let read ← nameRead? source
    let rhs ← nameRead? expected
    return ⟨.classIs read.val rhs.val, .classIs read.property rhs.property⟩
  | .classValueIs left right => do
    let lhs ← nameRead? left
    let rhs ← nameRead? right
    return ⟨.classValueIs lhs.val rhs.val, .classValueIs lhs.property rhs.property⟩
  | .isNone source =>
    (nameRead? source).map fun read => ⟨.isNone read.val, .isNone read.property⟩
  | .instanceDictionary source =>
    (nameRead? source).map fun receiver => ⟨.instanceDictionary receiver.val, .instanceDictionary receiver.property⟩
  | .readAttribute source field =>
    (nameRead? source).map fun receiver => ⟨.readAttribute receiver.val field, .readAttribute receiver.property⟩
  | .dictionaryDisplay entries => some ⟨.dictionaryDisplay entries, .dictionaryDisplay entries⟩
  | .explicitTypeNew source cls name bases space => do
    let r ← nameRead? source
    let m ← nameRead? cls
    let n ← nameRead? name
    let b ← nameRead? bases
    let s ← nameRead? space
    return ⟨.explicitTypeNew ⟨r.val, m.val, n.val, b.val, s.val⟩,
      .explicitTypeNew r.property m.property n.property b.property s.property⟩
  | .stockObjectNe left right => do
    let lhs ← nameRead? left
    let rhs ← nameRead? right
    return ⟨.stockObjectNe lhs.val rhs.val, .stockObjectNe lhs.property rhs.property⟩
  | .eqNames left right => do
    let lhs ← nameRead? left
    let rhs ← nameRead? right
    return ⟨.stockEquality false lhs.val.operand rhs.val.operand, .eqNames lhs.property rhs.property⟩
  | .eqTuple source items => (nameRead? source).map fun read =>
      ⟨.stockEquality false read.val.operand (.tuple items), .eqTuple read.property⟩
  | .eqDictionary source entries => (nameRead? source).map fun read =>
      ⟨.stockEquality false read.val.operand (.dictionaryDisplay entries), .eqDictionary read.property⟩
  | .eqItemInt source key right => (nameRead? source).map fun read =>
      ⟨.stockEquality false (.sequenceIndex read.val.operand (.literal (.text key))) (.literal (.int right)),
        .eqItemInt read.property⟩
  | .tupleIndex receiver index =>
    some ⟨.tupleIndex (tupleIndexOperand receiver) (tupleIndexOperand index), .tupleIndex receiver index⟩
  | .eqTupleIndexInt receiver index right =>
    some ⟨.stockEquality false (.tupleIndex (tupleIndexOperand receiver) (tupleIndexOperand index))
      (.literal (.int right)), .eqTupleIndexInt receiver index right⟩
  | .eqTupleLen source argument right => do
    let callee ← nameRead? source
    let actual ← nameRead? argument
    return ⟨.stockEquality false (.tupleLen callee.val actual.val) (.literal (.int right)),
      .eqTupleLen callee.property actual.property⟩
  | .dictLacks key source => (nameRead? source).map fun read =>
      ⟨.dictionaryMembership true (.literal (.text key)) read.val.operand, .dictLacks read.property⟩
  | .eqText (.read slot) right => some ⟨.eqText (.slot slot) right, .eqTextSlot slot right⟩
  | .eqText (.globalName name) right => some ⟨.eqText (.global name) right, .eqTextGlobal name right⟩
  | .eqInt (.read slot) right => some ⟨.eqInt (.slot slot) right, .eqIntSlot slot right⟩
  | .eqInt (.globalName name) right => some ⟨.eqInt (.global name) right, .eqIntGlobal name right⟩
  | .add left right => do
    let lhs ← operand? left
    let rhs ← operand? right
    return ⟨.addInt lhs.val rhs.val, .addInt lhs.property rhs.property⟩
  | .mul left right => do
    let lhs ← operand? left
    let rhs ← operand? right
    return ⟨.binaryInt .mul lhs.val rhs.val, .mulInt lhs.property rhs.property⟩
  | .augmentName op left right => some ⟨.augmentName op left right, .augmentName op left right⟩
  | _ => none

inductive PreparedArgumentTranslation {layout : Layout} :
    Body.Expr layout → PreparedArgument layout → Prop where
  | name {source target} (read : NameReadTranslation source target) :
      PreparedArgumentTranslation source (.name target)
  | text (value : Core.Text) : PreparedArgumentTranslation (.text value) (.text value)
  | nullaryCall {source target} (callee : NameReadTranslation source target) :
      PreparedArgumentTranslation (.call source []) (.nullaryCall target)

def preparedArgument? {layout : Layout} : (source : Body.Expr layout) →
    Option {target // PreparedArgumentTranslation source target}
  | .text value => some ⟨.text value, .text value⟩
  | .call callee [] => (nameRead? callee).map fun read => ⟨.nullaryCall read.val, .nullaryCall read.property⟩
  | source => (nameRead? source).map fun read => ⟨.name read.val, .name read.property⟩

inductive PreparedArgumentsTranslation {layout : Layout} :
    List (Body.Expr layout) → List (PreparedArgument layout) → Prop where
  | nil : PreparedArgumentsTranslation [] []
  | cons {source target sources targets}
      (first : PreparedArgumentTranslation source target) (rest : PreparedArgumentsTranslation sources targets) :
      PreparedArgumentsTranslation (source :: sources) (target :: targets)

def preparedArguments? {layout : Layout} : (sources : List (Body.Expr layout)) →
    Option {arguments // PreparedArgumentsTranslation sources arguments}
  | [] => some ⟨[], .nil⟩
  | source :: rest => do
    let first ← preparedArgument? source
    let tail ← preparedArguments? rest
    return ⟨first.val :: tail.val, .cons first.property tail.property⟩

/-- Only prepared call operands use this rule. An outer call continues
to use its full frame and result continuation. -/
inductive ArgumentTranslation {layout : Layout} : Body.Expr layout → Operand layout → Prop where
  | operand {source target} (checked : OperandTranslation source target) : ArgumentTranslation source target
  | text (value : Core.Text) : ArgumentTranslation (.text value) (.literal (.text value))
  | preparedCall {source arguments receiver inputs}
      (callee : NameReadTranslation source receiver) (checked : PreparedArgumentsTranslation arguments inputs) :
      ArgumentTranslation (.call source arguments) (.preparedCall receiver inputs)

def argument? {layout : Layout} : (source : Body.Expr layout) →
    Option {target // ArgumentTranslation source target}
  | .text value => some ⟨.literal (.text value), .text value⟩
  | .call callee arguments => do
    let receiver ← nameRead? callee
    let inputs ← preparedArguments? arguments
    return ⟨.preparedCall receiver.val inputs.val, .preparedCall receiver.property inputs.property⟩
  | expression => (operand? expression).map fun checked => ⟨checked.val, .operand checked.property⟩

inductive ArgumentsTranslation {layout : Layout} : List (Body.Expr layout) → List (Operand layout) → Prop where
  | nil : ArgumentsTranslation [] []
  | cons {source target sources targets}
      (first : ArgumentTranslation source target) (rest : ArgumentsTranslation sources targets) :
      ArgumentsTranslation (source :: sources) (target :: targets)

def arguments? {layout : Layout} : (sources : List (Body.Expr layout)) →
    Option {targets // ArgumentsTranslation sources targets}
  | [] => some ⟨[], .nil⟩
  | source :: rest => do
    let argument ← argument? source
    let tail ← arguments? rest
    return ⟨argument.val :: tail.val, .cons argument.property tail.property⟩

open Core.Closure.Try (Action Filter Handler Plan)

inductive ListTranslation {Input Output : Type} (relation : Input → Output → Prop) :
    List Input → List Output → Prop where
  | nil : ListTranslation relation [] []
  | cons {first target rest targets} (head : relation first target)
      (tail : ListTranslation relation rest targets) :
      ListTranslation relation (first :: rest) (target :: targets)

def translateList? {Input Output : Type} {relation : Input → Output → Prop}
    (translate : (source : Input) → Option {target // relation source target}) :
    (source : List Input) → Option {targets // ListTranslation relation source targets}
  | [] => some ⟨[], .nil⟩
  | first :: rest => do
    let head ← translate first
    let tail ← translateList? translate rest
    return ⟨head.val :: tail.val, .cons head.property tail.property⟩

inductive TryActionTranslation {layout : Layout} :
    Body.TryAction layout → Action layout (Operand layout) → Prop where
  | store {slot source operand} (value : OperandTranslation source operand) :
      TryActionTranslation (.store slot source) (.store slot operand)
  | discard {source target} (translated : OperandTranslation source target) :
      TryActionTranslation (.discard source) (.discard target)
  | storeAttribute {receiver target name source operand}
      (rhs : ArgumentTranslation source operand) (object : OperandTranslation receiver target) :
      TryActionTranslation (.storeAttribute receiver name source) (.storeAttribute target name operand)
  | assert {source operand} (test : OperandTranslation source operand) :
      TryActionTranslation (.assert source) (.assert operand)
  | assertMessage {source operand message payload} (test : OperandTranslation source operand)
      (text : ArgumentTranslation message payload) :
      TryActionTranslation (.assert source (some message)) (.assert operand (some payload))
  | assertIntegerMessage {source tests message payload}
      (checked : ListTranslation OperandTranslation source tests) (read : OperandTranslation message payload) :
      TryActionTranslation (.assertIntegerMessage source message) (.assertIntegerMessage tests payload)
  | assertConjunction {source tests message payload}
      (checked : ListTranslation OperandTranslation source tests) (read : OperandTranslation message payload) :
      TryActionTranslation (.assertConjunction source message) (.assertConjunction tests payload)
  | reraise : TryActionTranslation .reraise .reraise

def tryAction? {layout : Layout} : (source : Body.TryAction layout) →
    Option {target // TryActionTranslation source target}
  | .store slot source => (operand? source).map fun value => ⟨.store slot value.val, .store value.property⟩
  | .discard source => (operand? source).map fun value => ⟨.discard value.val, .discard value.property⟩
  | .storeAttribute receiver name source => do
    let value ← argument? source
    let object ← operand? receiver
    return ⟨.storeAttribute object.val name value.val, .storeAttribute value.property object.property⟩
  | .assert source none => (operand? source).map fun test => ⟨.assert test.val, .assert test.property⟩
  | .assert source (some message) => do
    let test ← operand? source
    let payload ← argument? message
    return ⟨.assert test.val (some payload.val), .assertMessage test.property payload.property⟩
  | .assertIntegerMessage source message => do
    let tests ← translateList? operand? source
    let payload ← operand? message
    return ⟨.assertIntegerMessage tests.val payload.val, .assertIntegerMessage tests.property payload.property⟩
  | .assertConjunction source message => do
    let tests ← translateList? operand? source
    let payload ← operand? message
    return ⟨.assertConjunction tests.val payload.val, .assertConjunction tests.property payload.property⟩
  | .reraise => some ⟨.reraise, .reraise⟩

inductive FinallyStepTranslation {layout : Layout} :
    Body.FinallyStep layout → Core.Closure.Try.Finally.Step layout (Operand layout) → Prop where
  | action {source target} (checked : TryActionTranslation source target) :
      FinallyStepTranslation (.action source) (.action target)
  | storeGlobal {name source target} (read : OperandTranslation source target) :
      FinallyStepTranslation (.storeGlobal name source) (.storeGlobal name target)
  | ret {source target} (read : OperandTranslation source target) :
      FinallyStepTranslation (.ret source) (.ret target)

  | parallel {destinations source target} (read : ListTranslation OperandTranslation source target) :
      FinallyStepTranslation (.parallel destinations source) (.parallel destinations target)
  | branch {source target yes no first second} (read : OperandTranslation source target)
      (taken : ListTranslation FinallyStepTranslation yes first) (skipped : ListTranslation FinallyStepTranslation no second) :
      FinallyStepTranslation (.branch source yes no) (.branch target first second)
  | each {slot source target fresh body otherwise first second} (read : OperandTranslation source target)
      (iteration : ListTranslation FinallyStepTranslation body first) (normal : ListTranslation FinallyStepTranslation otherwise second) :
      FinallyStepTranslation (.each slot source fresh body otherwise) (.each slot target fresh first second)
  | while_ {source target body otherwise first second} (read : OperandTranslation source target)
      (iteration : ListTranslation FinallyStepTranslation body first) (normal : ListTranslation FinallyStepTranslation otherwise second) :
      FinallyStepTranslation (.while_ source body otherwise) (.while_ target first second)
  | breakOn {slot source target filter test} (input : OperandTranslation source target)
      (read : OperandTranslation filter test) :
      FinallyStepTranslation (.breakOn slot source filter) (.breakOn slot target test)
  | protect {body cleanup first second} (checked : ListTranslation FinallyStepTranslation body first)
      (always : ListTranslation FinallyStepTranslation cleanup second) :
      FinallyStepTranslation (.protect body cleanup) (.protect first second)
  | break_ : FinallyStepTranslation .break_ .break_
  | continue_ : FinallyStepTranslation .continue_ .continue_

mutual
  def finallyStep? {layout : Layout} : (source : Body.FinallyStep layout) →
      Option {target // FinallyStepTranslation source target}
    | .action source => (tryAction? source).map fun step => ⟨.action step.val, .action step.property⟩
    | .storeGlobal name source => (operand? source).map fun read => ⟨.storeGlobal name read.val, .storeGlobal read.property⟩
    | .ret source => (operand? source).map fun read => ⟨.ret read.val, .ret read.property⟩
    | .parallel destinations inputs =>
      (translateList? operand? inputs).map fun read => ⟨.parallel destinations read.val, .parallel read.property⟩
    | .branch source yes no => do
      let test ← operand? source
      let first ← finallySteps? yes
      let second ← finallySteps? no
      return ⟨.branch test.val first.val second.val, .branch test.property first.property second.property⟩
    | .each slot source fresh body otherwise => do
      let input ← operand? source
      let first ← finallySteps? body
      let second ← finallySteps? otherwise
      return ⟨.each slot input.val fresh first.val second.val, .each input.property first.property second.property⟩
    | .while_ source body otherwise => do
      let test ← operand? source
      let first ← finallySteps? body
      let second ← finallySteps? otherwise
      return ⟨.while_ test.val first.val second.val, .while_ test.property first.property second.property⟩
    | .breakOn slot source filter => do
      let input ← operand? source
      let test ← operand? filter
      return ⟨.breakOn slot input.val test.val, .breakOn input.property test.property⟩
    | .protect body cleanup => do
      let first ← finallySteps? body
      let second ← finallySteps? cleanup
      return ⟨.protect first.val second.val, .protect first.property second.property⟩
    | .break_ => some ⟨.break_, .break_⟩
    | .continue_ => some ⟨.continue_, .continue_⟩
  termination_by source => sizeOf source

  def finallySteps? {layout : Layout} : (source : List (Body.FinallyStep layout)) →
      Option {target // ListTranslation FinallyStepTranslation source target}
    | [] => some ⟨[], .nil⟩
    | head :: tail => do
      let item ← finallyStep? head
      let rest ← finallySteps? tail
      return ⟨item.val :: rest.val, .cons item.property rest.property⟩
  termination_by source => sizeOf source
end

inductive TryFilterTranslation {layout : Layout} :
    Filter (Body.Expr layout) → Filter (NameRead layout) → Prop where
  | named {source name} (read : NameReadTranslation source name) :
      TryFilterTranslation (.named source) (.named name)
  | tuple {source names} (reads : ListTranslation NameReadTranslation source names) :
      TryFilterTranslation (.tuple source) (.tuple names)

def tryFilter? {layout : Layout} : (source : Filter (Body.Expr layout)) →
    Option {target // TryFilterTranslation source target}
  | .named source => (nameRead? source).map fun name => ⟨.named name.val, .named name.property⟩
  | .tuple sources => (translateList? nameRead? sources).map fun names => ⟨.tuple names.val, .tuple names.property⟩

abbrev TryHandler (layout : Layout) := Handler layout (Operand layout) (NameRead layout)
abbrev TryPlan (layout : Layout) := Plan layout (Operand layout) (NameRead layout)

inductive TryHandlerTranslation {layout : Layout} : Body.TryHandler layout → TryHandler layout → Prop where
  | bare {source actions} (suite : ListTranslation TryActionTranslation source actions) :
      TryHandlerTranslation ⟨none, source⟩ ⟨none, actions⟩
  | filtered {source target filter checked} (test : TryFilterTranslation filter checked)
      (suite : ListTranslation TryActionTranslation source target) :
      TryHandlerTranslation ⟨some filter, source⟩ ⟨some checked, target⟩

def tryHandler? {layout : Layout} : (source : Body.TryHandler layout) →
    Option {target // TryHandlerTranslation source target}
  | ⟨none, body⟩ => (translateList? tryAction? body).map fun suite => ⟨⟨none, suite.val⟩, .bare suite.property⟩
  | ⟨some filter, body⟩ => do
    let test ← tryFilter? filter
    let suite ← translateList? tryAction? body
    return ⟨⟨some test.val, suite.val⟩, .filtered test.property suite.property⟩

structure TryPlanTranslation {layout : Layout} (source : Body.TryPlan layout) (target : TryPlan layout) : Prop where
  body : ListTranslation TryActionTranslation source.body target.body
  handlers : ListTranslation TryHandlerTranslation source.handlers target.handlers
  otherwise : ListTranslation TryActionTranslation source.otherwise target.otherwise

def tryPlan? {layout : Layout} (source : Body.TryPlan layout) : Option {target // TryPlanTranslation source target} := do
  let body ← translateList? tryAction? source.body
  let handlers ← translateList? tryHandler? source.handlers
  let otherwise ← translateList? tryAction? source.otherwise
  return ⟨⟨body.val, handlers.val, otherwise.val⟩, ⟨body.property, handlers.property, otherwise.property⟩⟩

def classPlan? {layout : Layout} (source : Class.Plan layout (Body.Expr layout)) :
    Option (Class.Plan layout (Operand layout)) := do
  let bases ← source.bases.mapM (Class.BasePart.mapM fun base => (argument? base).map Subtype.val)
  let metaclass ← source.metaclass.mapM fun source => (argument? source).map Subtype.val
  return ⟨source.name, bases, source.assignments, source.method, metaclass, source.prepareKeywords, source.hooks⟩

def fixedClassPlan? {layout : Layout} (source : Class.FixedPlan layout (Body.Expr layout)) :
    Option (Class.FixedPlan layout (Operand layout)) := do
  let base ← source.base.mapM fun expression => (argument? expression).map Subtype.val
  return ⟨source.name, base, source.assignments, source.expandBase⟩

def mutation? {layout : Layout} :
    Class.Mutation (Body.Expr layout) → Option (Class.Mutation (Operand layout))
  | .storeAttribute receiver field source => do
    let value ← argument? source
    let target ← argument? receiver
    return .storeAttribute target.val field value.val
  | .replaceDictionary receiver source => do
    let value ← argument? source
    let target ← argument? receiver
    return .replaceDictionary target.val value.val
  | .deleteDictionary receiver => (argument? receiver).map fun target => .deleteDictionary target.val
  | .storeItem receiver key source => do
    let value ← argument? source
    let target ← argument? receiver
    let index ← argument? key
    return .storeItem target.val index.val value.val
  | .deleteItem receiver key => do
    let target ← argument? receiver
    let index ← argument? key
    return .deleteItem target.val index.val
  | .augmentListInt .. => none

inductive Translation {layout : Layout} :
    Link.Code layout → Core.Closure.Executor.Body layout → Prop where
  | ret {source target} (value : OperandTranslation source target) :
      Translation (.ret source) (.ret target)
  | retCapturedInt (operator : Core.Closure.IntegerAugment) (first : Fin layout.captures)
      (right : Sum Int (Fin layout.captures)) :
      Translation (.ret (.capturedCallInt operator first right)) (.returnCapturedInt operator first right)
  /-- A final call through an ordinary local can reuse that local after
  the callee has finished. The local is outside the shared cell heap. -/
  | retLocalCall {slot arguments operands} (translated : ArgumentsTranslation arguments operands) :
      Translation (.ret (.call (.read (.local slot)) arguments))
        (.call (.local slot) (.read (.local slot)) operands (.ret (.read (.local slot))))
  | retGlobalCall {name arguments operands} (translated : ArgumentsTranslation arguments operands) :
      Translation (.ret (.call (.globalName name) arguments))
        (.returnCall (.readGlobal name) operands)
  | assert {source target rest next}
      (test : OperandTranslation source target) (tail : Translation rest next) :
      Translation (.assert source rest) (.assert target next)
  | assertCallEqual {callee function expected rest next}
      (read : OperandTranslation callee function) (tail : Translation rest next) :
      Translation (.assertCallEqual callee expected rest) (.callTo (.assertEqual expected) function [] next)
  | assertFreeVars {source receiver needle expected rest next}
      (read : NameReadTranslation source receiver) (tail : Translation rest next) :
      Translation (.assertFreeVars source needle expected rest)
        (.assertFreevars ⟨receiver, needle, expected⟩ next)
  | assertCellVars {source receiver needle rest next}
      (read : NameReadTranslation source receiver) (tail : Translation rest next) :
      Translation (.assertCellVars source needle rest) (.assertCellvars ⟨receiver, needle⟩ next)
  | assertCodeNames {source receiver needle rest next}
      (read : NameReadTranslation source receiver) (tail : Translation rest next) :
      Translation (.assertCodeNames source needle rest) (.assertCodeNames ⟨receiver, needle⟩ next)
  | discardCall {callee arguments function operands rest next}
      (calleeTranslation : OperandTranslation callee function)
      (argumentTranslation : ArgumentsTranslation arguments operands) (tail : Translation rest next) :
      Translation (.discardCall callee arguments rest) (.callTo .discard function operands next)
  | defineClass {slot source plan method rest next} (checked : classPlan? source = some plan)
      (tail : Translation rest next) :
      Translation (.defineClass slot source method rest) (.defineClass slot plan next)
  | mutate {source target rest next} (checked : mutation? source = some target)
      (tail : Translation rest next) :
      Translation (.mutate source rest) (.mutate target next)
  | tryExcept {source target rest next} (plan : TryPlanTranslation source target) (tail : Translation rest next) :
      Translation (.tryExcept source rest) (.tryExcept target next)
  | tryFinally {body cleanup first final rest next}
      (bodySteps : ListTranslation FinallyStepTranslation body first)
      (cleanupSteps : ListTranslation FinallyStepTranslation cleanup final) (tail : Translation rest next) :
      Translation (.tryFinally body cleanup rest) (.tryFinally (.inBody first final) next)
  | tryBareElse {body handler otherwise first arm normal rest next}
      (bodySteps : ListTranslation FinallyStepTranslation body first)
      (handlerSteps : ListTranslation FinallyStepTranslation handler arm)
      (elseSteps : ListTranslation FinallyStepTranslation otherwise normal) (tail : Translation rest next) :
      Translation (.tryBareElse body handler otherwise rest) (.tryFinally (.inRecover first arm normal) next)
  | tryClass {destination sourceClass targetClass source target rest next}
      (checked : fixedClassPlan? sourceClass = some targetClass)
      (plan : TryPlanTranslation source target) (tail : Translation rest next) :
      Translation (.tryClass destination sourceClass source rest) (.tryClass destination targetClass target next)
  | tryCall {callee loaded source target rest next} (operand : OperandTranslation callee loaded)
      (plan : TryPlanTranslation source target) (tail : Translation rest next) :
      Translation (.tryCall callee source rest) (.tryCall loaded target next)
  | assignGlobal {name source target rest next}
      (value : OperandTranslation source target) (tail : Translation rest next) :
      Translation (.assignGlobal name source rest) (.storeGlobal name target next)
  | assign {slot source target rest next}
      (value : OperandTranslation source target) (tail : Translation rest next) :
      Translation (.assign slot source rest) (.store slot target next)
  | call {slot callee arguments function operands rest next}
      (calleeTranslation : OperandTranslation callee function)
      (argumentTranslation : ArgumentsTranslation arguments operands) (tail : Translation rest next) :
      Translation (.assign slot (.call callee arguments) rest) (.call slot function operands next)
  | closure {slot path ref captures rest next} (tail : Translation rest next) :
      Translation (.closure slot path ref captures rest) (.store slot (.closure ref captures) next)
  | returnClosure (path : Source.BlockPath) (ref : Core.Closure.CodeRef)
      (captures : Fin ref.layout.captures → Core.Closure.CaptureSlot layout) :
      Translation (.returnClosure path ref captures none) (.ret (.closure ref captures))
  | returnClosureCall {path ref captures arguments operands} (translated : ArgumentsTranslation arguments operands) :
      Translation (.returnClosure path ref captures (some arguments)) (.returnCall (.closure ref captures) operands)

def lowerCode {layout : Layout} : (code : Link.Code layout) →
    Option {target // Translation code target}
  | .returnClosure path ref captures none => some ⟨.ret (.closure ref captures), .returnClosure path ref captures⟩
  | .returnClosure _ ref captures (some arguments) => do
    let operands ← arguments? arguments
    return ⟨.returnCall (.closure ref captures) operands.val, .returnClosureCall operands.property⟩
  | .ret (.call (.read (.local slot)) arguments) => do
    let operands ← arguments? arguments
    return ⟨.call (.local slot) (.read (.local slot)) operands.val (.ret (.read (.local slot))),
      .retLocalCall operands.property⟩
  | .ret (.call (.globalName name) arguments) => do
    let operands ← arguments? arguments
    return ⟨.returnCall (.readGlobal name) operands.val, .retGlobalCall operands.property⟩
  | .ret (.capturedCallInt operator first right) =>
    some ⟨.returnCapturedInt operator first right, .retCapturedInt operator first right⟩
  | .ret expression => do
    let operand ← operand? expression
    return ⟨.ret operand.val, .ret operand.property⟩
  | .assert test rest => do
    let operand ← operand? test
    let tail ← lowerCode rest
    return ⟨.assert operand.val tail.val, .assert operand.property tail.property⟩
  | .assertCallEqual callee expected rest => do
    let function ← operand? callee
    let tail ← lowerCode rest
    return ⟨.callTo (.assertEqual expected) function.val [] tail.val,
      .assertCallEqual function.property tail.property⟩
  | .assertFreeVars source needle expected rest => do
    let receiver ← nameRead? source
    let tail ← lowerCode rest
    return ⟨.assertFreevars ⟨receiver.val, needle, expected⟩ tail.val,
      .assertFreeVars receiver.property tail.property⟩
  | .assertCellVars source needle rest => do
    let receiver ← nameRead? source
    let tail ← lowerCode rest
    return ⟨.assertCellvars ⟨receiver.val, needle⟩ tail.val, .assertCellVars receiver.property tail.property⟩
  | .assertCodeNames source needle rest => do
    let receiver ← nameRead? source
    let tail ← lowerCode rest
    return ⟨.assertCodeNames ⟨receiver.val, needle⟩ tail.val, .assertCodeNames receiver.property tail.property⟩
  | .discardCall callee arguments rest => do
    let function ← operand? callee
    let operands ← arguments? arguments
    let tail ← lowerCode rest
    return ⟨.callTo .discard function.val operands.val tail.val,
      .discardCall function.property operands.property tail.property⟩
  | .defineClass slot source _ rest => do
    match checked : classPlan? source with
    | none => none
    | some plan =>
      let tail ← lowerCode rest
      return ⟨.defineClass slot plan tail.val, .defineClass checked tail.property⟩
  | .mutate source rest => do
    match checked : mutation? source with
    | none => none
    | some mutation =>
      let tail ← lowerCode rest
      return ⟨.mutate mutation tail.val, .mutate checked tail.property⟩
  | .tryExcept source rest => do
    let plan ← tryPlan? source
    let tail ← lowerCode rest
    return ⟨.tryExcept plan.val tail.val, .tryExcept plan.property tail.property⟩
  | .tryFinally body cleanup rest => do
    let first ← translateList? finallyStep? body
    let final ← translateList? finallyStep? cleanup
    let tail ← lowerCode rest
    return ⟨.tryFinally (.inBody first.val final.val) tail.val, .tryFinally first.property final.property tail.property⟩
  | .tryBareElse body handler otherwise rest => do
    let first ← translateList? finallyStep? body
    let arm ← translateList? finallyStep? handler
    let normal ← translateList? finallyStep? otherwise
    let tail ← lowerCode rest
    return ⟨.tryFinally (.inRecover first.val arm.val normal.val) tail.val,
      .tryBareElse first.property arm.property normal.property tail.property⟩
  | .tryClass destination sourceClass source rest => do
    match checked : fixedClassPlan? sourceClass with
    | none => none
    | some classPlan =>
      let plan ← tryPlan? source
      let tail ← lowerCode rest
      return ⟨.tryClass destination classPlan plan.val tail.val, .tryClass checked plan.property tail.property⟩
  | .tryCall callee source rest => do
    let operand ← operand? callee
    let plan ← tryPlan? source
    let tail ← lowerCode rest
    return ⟨.tryCall operand.val plan.val tail.val, .tryCall operand.property plan.property tail.property⟩
  | .assignGlobal name expression rest => do
    let operand ← operand? expression
    let tail ← lowerCode rest
    return ⟨.storeGlobal name operand.val tail.val, .assignGlobal operand.property tail.property⟩
  | .assign slot (.call callee arguments) rest => do
    let function ← operand? callee
    let operands ← arguments? arguments
    let tail ← lowerCode rest
    return ⟨.call slot function.val operands.val tail.val, .call function.property operands.property tail.property⟩
  | .assign slot expression rest => do
    let operand ← operand? expression
    let tail ← lowerCode rest
    return ⟨.store slot operand.val tail.val, .assign operand.property tail.property⟩
  | .closure slot _ ref captures rest => do
    let tail ← lowerCode rest
    return ⟨.store slot (.closure ref captures) tail.val, .closure tail.property⟩

inductive Error where
  | frontend (failure : Body.Error)
  | bodyProfile (path : Source.BlockPath)
  | entryCaptures
  deriving Repr

abbrev ExecutorEntry := Entry Core.Closure.Executor.Body

def executorEntry (block : Link.Block) (body : Core.Closure.Executor.Body block.entry.layout) : ExecutorEntry :=
  ⟨block.entry.layout,
    { parameters := block.entry.definition.parameters
      body := body
      freevars := block.entry.definition.freevars
      cellvars := block.entry.definition.cellvars
      codeNames := block.entry.definition.codeNames
      varnames := block.entry.definition.varnames
      fixedNames := block.entry.definition.fixedNames
      collectPositionals := block.entry.definition.collectPositionals
      savedPositionals := block.entry.definition.savedPositionals,
      exactNullary := block.entry.definition.exactNullary
      keywordCollector := block.entry.definition.keywordCollector }⟩

inductive TableTranslation : List Link.Block → List ExecutorEntry → Prop where
  | nil : TableTranslation [] []
  | cons {block : Link.Block} {body : Core.Closure.Executor.Body block.entry.layout}
      {blocks entries} (head : Translation block.entry.definition.body body)
      (tail : TableTranslation blocks entries) :
      TableTranslation (block :: blocks) (executorEntry block body :: entries)

def lowerTable : (blocks : List Link.Block) → Except Error {entries // TableTranslation blocks entries}
  | [] => .ok ⟨[], .nil⟩
  | block :: rest => do
    let some body := lowerCode block.entry.definition.body | throw (.bodyProfile block.path)
    let tail ← lowerTable rest
    return ⟨executorEntry block body.val :: tail.val, .cons body.property tail.property⟩

structure Compiled (source : Source.Module) where
  sourceBody : Body.Compiled source
  entries : List ExecutorEntry
  lowered : TableTranslation (Link.link sourceBody).blocks entries
  entryCapturesEmpty : (Link.link sourceBody).entry.layout.captures = 0

def Compiled.entry {source : Source.Module} (compiled : Compiled source) : CodeRef :=
  (Link.link compiled.sourceBody).entry

def Compiled.table {source : Source.Module} (compiled : Compiled source) : Core.Closure.Executor.CodeTable :=
  fun key => compiled.entries[key]?

def compile (source : Source.Module) : Except Error (Compiled source) := do
  let body ← (Body.compile source).mapError .frontend
  let program := Link.link body
  if emptyCaptures : program.entry.layout.captures = 0 then
    let table ← lowerTable program.blocks
    return ⟨body, table.val, table.property, emptyCaptures⟩
  else throw .entryCaptures

inductive StartError where
  | resolve (failure : Core.Closure.Dispatch.Failure)
  | bind (failure : Core.Closure.Failure)
  deriving Repr

def start {source : Source.Module} (compiled : Compiled source) (arguments : List Value) :
    Except StartError State := do
  let definition ← (Core.Closure.Dispatch.resolve compiled.table compiled.entry).mapError .resolve
  let heap := Heap.empty
  let (heap, frame) := Core.Closure.Frame.fresh (layout := compiled.entry.layout) heap
    (fun index => Fin.elim0 (Fin.cast compiled.entryCapturesEmpty index))
  let environment ← (Core.Closure.Call.bindPositional definition.parameters arguments (heap, frame)).mapError .bind
  return .running environment.1 environment.2 definition.body []

def run {source : Source.Module} (compiled : Compiled source) (arguments : List Value) (fuel : Nat) :
    Except StartError (List Event × State) := do
  let state ← start compiled arguments
  return Core.Closure.Executor.runPrefix compiled.table fuel state

end Silmaril.Languages.Python.Compile.Closure.Run
