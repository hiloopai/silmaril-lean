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

inductive OperandTranslation {layout : Layout} : Body.Expr layout → Operand layout → Prop where
  | none : OperandTranslation .none (.literal .none)
  | integer (value : Int) : OperandTranslation (.integer value) (.literal (.int value))
  | text (value : Core.Text) : OperandTranslation (.text value) (.literal (.text value))
  | boolean (value : Bool) : OperandTranslation (.boolean value) (.literal (.bool value))
  | read (slot : Core.Closure.Slot layout) : OperandTranslation (.read slot) (.read slot)
  | tuple (items : List (Core.Closure.TupleItem layout)) : OperandTranslation (.tuple items) (.tuple items)
  | globalName (name : Source.Name) : OperandTranslation (.globalName name) (.readGlobal name)
  | readStockClass {source receiver} (read : NameReadTranslation source receiver) :
      OperandTranslation (.readStockClass source) (.readStockClass receiver)
  | instanceDictionary {source receiver} (read : NameReadTranslation source receiver) :
      OperandTranslation (.instanceDictionary source) (.instanceDictionary receiver)
  | readAttribute {source receiver field} (read : NameReadTranslation source receiver) :
      OperandTranslation (.readAttribute source field) (.readAttribute receiver field)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry) :
      OperandTranslation (.dictionaryDisplay entries) (.dictionaryDisplay entries)
  | stockObjectNe {left right lhs rhs}
      (first : NameReadTranslation left lhs) (second : NameReadTranslation right rhs) :
      OperandTranslation (.stockObjectNe left right) (.stockObjectNe lhs rhs)
  | eqIntSlot (slot : Core.Closure.Slot layout) (right : Int) :
      OperandTranslation (.eqInt (.read slot) right) (.eqInt (.slot slot) right)
  | eqIntGlobal (name : Source.Name) (right : Int) :
      OperandTranslation (.eqInt (.globalName name) right) (.eqInt (.global name) right)

  | addInt {left right lhs rhs} (first : OperandTranslation left lhs) (second : OperandTranslation right rhs) :
      OperandTranslation (.add left right) (.addInt lhs rhs)
  | mulInt {left right lhs rhs} (first : OperandTranslation left lhs) (second : OperandTranslation right rhs) :
      OperandTranslation (.mul left right) (.binaryInt .mul lhs rhs)

def operand? {layout : Layout} : (source : Body.Expr layout) →
    Option {target // OperandTranslation source target}
  | .tuple items => some ⟨.tuple items, .tuple items⟩
  | .none => some ⟨.literal .none, .none⟩
  | .integer value => some ⟨.literal (.int value), .integer value⟩
  | .text value => some ⟨.literal (.text value), .text value⟩
  | .boolean value => some ⟨.literal (.bool value), .boolean value⟩
  | .read slot => some ⟨.read slot, .read slot⟩
  | .globalName name => some ⟨.readGlobal name, .globalName name⟩
  | .readStockClass source =>
    (nameRead? source).map fun receiver => ⟨.readStockClass receiver.val, .readStockClass receiver.property⟩
  | .instanceDictionary source =>
    (nameRead? source).map fun receiver => ⟨.instanceDictionary receiver.val, .instanceDictionary receiver.property⟩
  | .readAttribute source field =>
    (nameRead? source).map fun receiver => ⟨.readAttribute receiver.val field, .readAttribute receiver.property⟩
  | .dictionaryDisplay entries => some ⟨.dictionaryDisplay entries, .dictionaryDisplay entries⟩
  | .stockObjectNe left right => do
    let lhs ← nameRead? left
    let rhs ← nameRead? right
    return ⟨.stockObjectNe lhs.val rhs.val, .stockObjectNe lhs.property rhs.property⟩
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
  | storeAttribute {receiver target name source operand}
      (rhs : ArgumentTranslation source operand) (object : OperandTranslation receiver target) :
      TryActionTranslation (.storeAttribute receiver name source) (.storeAttribute target name operand)
  | assert {source operand} (test : OperandTranslation source operand) :
      TryActionTranslation (.assert source) (.assert operand)
  | assertMessage {source operand message payload} (test : OperandTranslation source operand)
      (text : ArgumentTranslation message payload) :
      TryActionTranslation (.assert source (some message)) (.assert operand (some payload))
  | reraise : TryActionTranslation .reraise .reraise

def tryAction? {layout : Layout} : (source : Body.TryAction layout) →
    Option {target // TryActionTranslation source target}
  | .store slot source => (operand? source).map fun value => ⟨.store slot value.val, .store value.property⟩
  | .storeAttribute receiver name source => do
    let value ← argument? source
    let object ← operand? receiver
    return ⟨.storeAttribute object.val name value.val, .storeAttribute value.property object.property⟩
  | .assert source none => (operand? source).map fun test => ⟨.assert test.val, .assert test.property⟩
  | .assert source (some message) => do
    let test ← operand? source
    let payload ← argument? message
    return ⟨.assert test.val (some payload.val), .assertMessage test.property payload.property⟩
  | .reraise => some ⟨.reraise, .reraise⟩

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
  let bases ← source.bases.mapM fun base => (argument? base).map Subtype.val
  return ⟨source.name, bases, source.assignments, source.method⟩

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

inductive Translation {layout : Layout} :
    Link.Code layout → Core.Closure.Executor.Body layout → Prop where
  | ret {source target} (value : OperandTranslation source target) :
      Translation (.ret source) (.ret target)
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
  | .ret expression => do
    let operand ← operand? expression
    return ⟨.ret operand.val, .ret operand.property⟩
  | .assert test rest => do
    let operand ← operand? test
    let tail ← lowerCode rest
    return ⟨.assert operand.val tail.val, .assert operand.property tail.property⟩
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
      varnames := block.entry.definition.varnames }⟩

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
