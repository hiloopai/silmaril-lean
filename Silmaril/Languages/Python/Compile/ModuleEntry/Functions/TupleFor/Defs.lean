module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry.Defs
public import Silmaril.Languages.Python.Core.Control.BoundedFor.Defs

/-! The checked module client of bounded iteration, integer guards and
protected suites with a single unbound typed handler. Literal text stores
and live name-to-literal text guards also use this cursor. No calls or dynamic
iterators are admitted. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor

open Source (Scope Stmt Expr Name)
open Core.Control.BoundedFor (Suite Cursor)

structure Target (scope : Scope) where
  val : Name
  reference : GlobalReference scope val

inductive Test (scope : Scope) where
  | operand (value : Operand scope)
  | intLE (left right : Operand scope)
  | intLT (left right : Operand scope)
  | residueEqual (value : Operand scope) (divisor expected : Int)
  | intGreater (orEqual : Bool) (left right : Operand scope)
  | both (left right : Test scope)
  | either (left right : Test scope)
  | textEqual (name : Name) (reference : GlobalReference scope name) (literal : Core.Text)

def literalText? (points : List UInt32) : Option Core.Text :=
  if points.length ≤ 128 then Core.Text.ofPoints? points else none

def signedInt? : Expr → Option Int
  | .integer n => some n
  | .unary .negative (.integer n) => some (-n)
  | _ => none

def counterOperator? : Source.BinaryOperator → Option Core.Closure.IntegerAugment
  | .add => some .add
  | .sub => some .sub
  | _ => none

inductive TestOf (scope : Scope) : Expr → Test scope → Prop where
  | operand {source value} (checked : OperandTranslation scope source value) :
      TestOf scope source (.operand value)
  | intLE {left right lhs rhs} (first : OperandTranslation scope left lhs)
      (second : OperandTranslation scope right rhs) :
      TestOf scope (.comparison left [(.le, right)]) (.intLE lhs rhs)
  | intLT {left right lhs rhs} (first : OperandTranslation scope left lhs)
      (second : OperandTranslation scope right rhs) :
      TestOf scope (.comparison left [(.lt, right)]) (.intLT lhs rhs)
  | residueEqual {left right value divisor expected} (read : OperandTranslation scope left value)
      (literal : signedInt? right = some expected) (bounded : 0 < divisor ∧ divisor ≤ 64) :
      TestOf scope (.comparison (.binary .modulo left (.integer divisor)) [(.eq, right)])
        (.residueEqual value divisor expected)
  | intGT {left right lhs rhs} (first : OperandTranslation scope left lhs)
      (second : OperandTranslation scope right rhs) :
      TestOf scope (.comparison left [(.gt, right)]) (.intGreater false lhs rhs)
  | intGE {left right lhs rhs} (first : OperandTranslation scope left lhs)
      (second : OperandTranslation scope right rhs) :
      TestOf scope (.comparison left [(.ge, right)]) (.intGreater true lhs rhs)
  | both {left right lhs rhs} (first : TestOf scope left lhs) (second : TestOf scope right rhs) :
      TestOf scope (.booleanOp .and_ [left, right]) (.both lhs rhs)
  | either {left right lhs rhs} (first : TestOf scope left lhs) (second : TestOf scope right rhs) :
      TestOf scope (.booleanOp .or_ [left, right]) (.either lhs rhs)
  | textEqual {name points literal} (reference : GlobalReference scope name)
      (checked : literalText? points = some literal) :
      TestOf scope (.comparison (.name name) [(.eq, .text points)]) (.textEqual name reference literal)

def checkTest (scope : Scope) : (source : Expr) → Option {test // TestOf scope source test}
  | .comparison left [(.le, right)] => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    return ⟨.intLE lhs.val rhs.val, .intLE lhs.property rhs.property⟩
  | .comparison left [(.lt, right)] => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    return ⟨.intLT lhs.val rhs.val, .intLT lhs.property rhs.property⟩
  | .comparison (.binary .modulo left (.integer divisor)) [(.eq, right)] => do
    let value ← (lowerOperand scope left).toOption
    if bounded : 0 < divisor ∧ divisor ≤ 64 then
      match literal : signedInt? right with
      | some expected => return ⟨.residueEqual value divisor expected, .residueEqual value.property literal bounded⟩
      | none => none
    else none
  | .comparison left [(.gt, right)] => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    return ⟨.intGreater false lhs.val rhs.val, .intGT lhs.property rhs.property⟩
  | .comparison left [(.ge, right)] => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    return ⟨.intGreater true lhs.val rhs.val, .intGE lhs.property rhs.property⟩
  | .comparison (.name name) [(.eq, .text points)] => do
    let reference ← globalReference? scope name
    match checked : literalText? points with
    | some literal => return ⟨.textEqual name reference literal, .textEqual reference checked⟩
    | none => none
  | .booleanOp .and_ [left, right] => do
    let lhs ← checkTest scope left
    let rhs ← checkTest scope right
    return ⟨.both lhs.val rhs.val, .both lhs.property rhs.property⟩
  | source => do
    let checked ← (lowerOperand scope source).toOption
    return ⟨.operand checked.val, .operand checked.property⟩
termination_by source => sizeOf source

/-- The guarded protected-call path needs only two checked live name reads. -/
def nameOr? (scope : Scope) : (source : Expr) → Option {test // TestOf scope source test}
  | .booleanOp .or_ [.name left, .name right] => do
    let lhs ← globalReference? scope left
    let rhs ← globalReference? scope right
    return ⟨.either (.operand (.read left lhs)) (.operand (.read right rhs)),
      .either (.operand (.read left lhs)) (.operand (.read right rhs))⟩
  | _ => none

structure Update (scope : Scope) where
  binding : Target scope
  operator : Core.Closure.IntegerAugment
  delta : Int

inductive UpdateOf (scope : Scope) : Stmt → Update scope → Prop where
  | checked {name operator source op delta} (reference : GlobalReference scope name)
      (operation : counterOperator? operator = some op) (amount : signedInt? source = some delta)
      (bounded : delta.natAbs ≤ 64) :
      UpdateOf scope (.augAssign name operator source) ⟨⟨name, reference⟩, op, delta⟩

def update? (scope : Scope) : (source : Stmt) → Option {update // UpdateOf scope source update}
  | .augAssign name operator source => do
    let reference ← globalReference? scope name
    match operation : counterOperator? operator, amount : signedInt? source with
    | some op, some delta =>
      if bounded : delta.natAbs ≤ 64 then
        return ⟨⟨⟨name, reference⟩, op, delta⟩, .checked reference operation amount bounded⟩
      else none
    | _, _ => none
  | _ => none

inductive Atom (scope : Scope) where
  | assign (binding : Target scope) (value : Operand scope)
  | assignText (binding : Target scope) (value : Core.Text)
  | subtract (binding : Target scope) (left right : Operand scope)
  | augment (binding : Target scope) (operator : Core.Closure.IntegerAugment) (delta : Int)
  | appendInt (receiver : Target scope) (value : Operand scope)
  | assertion (condition : Test scope)
  | raiseName (operand : ExceptionalTry.RaiseName scope)

abbrev Code (scope : Scope) := Suite (Target scope) (Atom scope) (Test scope)
abbrev Progress (scope : Scope) (error : Type) := Cursor (Target scope) (Atom scope) (Test scope) error

inductive Checked (scope : Scope) : Nat → List Stmt → Code scope → Prop where
  | done {depth} : Checked scope depth [] .done
  | pass {depth rest tail} (next : Checked scope depth rest tail) :
      Checked scope depth (.pass :: rest) tail
  | assign {depth name source rest value tail} (reference : GlobalReference scope name)
      (checked : OperandTranslation scope source value) (next : Checked scope depth rest tail) :
      Checked scope depth (.assignTargets [.name name] source :: rest) (.step (.assign ⟨name, reference⟩ value) tail)
  | assignText {depth name points rest value tail} (reference : GlobalReference scope name)
      (checked : literalText? points = some value) (next : Checked scope depth rest tail) :
      Checked scope depth (.assignTargets [.name name] (.text points) :: rest)
        (.step (.assignText ⟨name, reference⟩ value) tail)
  | subtract {depth name left right rest lhs rhs tail} (reference : GlobalReference scope name)
      (first : OperandTranslation scope left lhs) (second : OperandTranslation scope right rhs)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.assignTargets [.name name] (.binary .sub left right) :: rest)
        (.step (.subtract ⟨name, reference⟩ lhs rhs) tail)
  | augment {depth statement update rest tail} (selected : UpdateOf scope statement update)
      (next : Checked scope depth rest tail) :
      Checked scope depth (statement :: rest)
        (.step (.augment update.binding update.operator update.delta) tail)
  | appendInt {depth name source value rest tail} (live : 0 < depth)
      (reference : GlobalReference scope name) (argument : OperandTranslation scope source value)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.expression (.callWith (.attribute (.name name) "append") [(.positional, source)]) :: rest)
        (.step (.appendInt ⟨name, reference⟩ value) tail)
  | assertion {depth condition rest test tail} (checked : TestOf scope condition test)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.assert_ condition none :: rest) (.step (.assertion test) tail)
  | branch {depth condition body otherwise rest test yes no tail} (checked : TestOf scope condition test)
      (positive : Checked scope depth body yes) (negative : Checked scope depth otherwise no)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.if_ condition body otherwise :: rest) (.choose test yes no tail)
  | each {depth name elements items body otherwise rest code exhausted tail}
      (reference : GlobalReference scope name) (closed : elements.mapM signedInt? = some items)
      (size : items.length ≤ 8) (bounded : depth < 2)
      (iteration : Checked scope (depth + 1) body code) (normal : Checked scope depth otherwise exhausted)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.for_ (.name name) (.tuple elements) body otherwise :: rest)
        (.each ⟨name, reference⟩ items code exhausted tail)
  | while_ {depth left right lhs rhs body otherwise rest code exhausted tail}
      (first : OperandTranslation scope left lhs) (second : OperandTranslation scope right rhs)
      (bounded : depth < 2) (iteration : Checked scope (depth + 1) body code)
      (normal : Checked scope depth otherwise exhausted) (next : Checked scope depth rest tail) :
      Checked scope depth (.while_ (.comparison left [(.gt, right)]) body otherwise :: rest)
        (.while_ (.intGreater false lhs rhs) code exhausted tail)
  | whileLess {depth left right lhs rhs body otherwise rest code exhausted tail}
      (first : OperandTranslation scope left lhs) (second : OperandTranslation scope right rhs)
      (bounded : depth < 2) (iteration : Checked scope (depth + 1) body code)
      (normal : Checked scope depth otherwise exhausted) (next : Checked scope depth rest tail) :
      Checked scope depth (.while_ (.comparison left [(.lt, right)]) body otherwise :: rest)
        (.while_ (.intLT lhs rhs) code exhausted tail)
  | whileTrue {depth body otherwise rest code exhausted tail}
      (bounded : depth < 2) (iteration : Checked scope (depth + 1) body code)
      (normal : Checked scope depth otherwise exhausted) (next : Checked scope depth rest tail) :
      Checked scope depth (.while_ (.boolean true) body otherwise :: rest)
        (.while_ (.operand (.boolean true)) code exhausted tail)
  | finallyOnly {depth body cleanup rest code final tail}
      (nonempty : cleanup.isEmpty = false)
      (first : Checked scope depth body code) (last : Checked scope depth cleanup final)
      (next : Checked scope depth rest tail) :
      Checked scope depth (.try_ body [] [] cleanup :: rest) (.protect code final tail)
  | typedHandler {depth name body handler otherwise cleanup rest code arm normal final tail}
      (reference : GlobalReference scope name) (first : Checked scope depth body code)
      (caught : Checked scope depth handler arm) (exhausted : Checked scope depth otherwise normal)
      (last : Checked scope depth cleanup final) (next : Checked scope depth rest tail) :
      Checked scope depth (.try_ body [⟨some (.name name), none, handler⟩] otherwise cleanup :: rest)
        (.protect (.recover ⟨name, reference⟩ code arm normal .done) final tail)
  | break_ {depth rest skipped} (live : 0 < depth) (checked : Checked scope depth rest skipped) :
      Checked scope depth (.break_ :: rest) .break_
  | continue_ {depth rest skipped} (live : 0 < depth) (checked : Checked scope depth rest skipped) :
      Checked scope depth (.continue_ :: rest) .continue_
  | reraise {depth rest skipped} (checked : Checked scope depth rest skipped) :
      Checked scope depth (.raise_ none none :: rest) .reraise
  | raiseName {depth statement operand rest tail} (raised : ExceptionalTry.RaiseName.Translation scope statement operand)
      (next : Checked scope depth rest tail) :
      Checked scope depth (statement :: rest) (.step (.raiseName operand) tail)

def check (scope : Scope) (depth : Nat) : (source : List Stmt) → Option {code // Checked scope depth source code}
  | [] => some ⟨.done, .done⟩
  | .break_ :: rest => do
    if live : 0 < depth then
      let skipped ← check scope depth rest
      return ⟨.break_, .break_ live skipped.property⟩
    else none
  | .continue_ :: rest => do
    if live : 0 < depth then
      let skipped ← check scope depth rest
      return ⟨.continue_, .continue_ live skipped.property⟩
    else none
  | .raise_ none none :: rest => do
    let skipped ← check scope depth rest
    return ⟨.reraise, .reraise skipped.property⟩
  | .raise_ (some (.name name)) none :: rest => do
    let reference ← globalReference? scope name
    let next ← check scope depth rest
    return ⟨.step (.raiseName ⟨name, reference⟩) next.val, .raiseName (.named name reference) next.property⟩
  | .try_ body [] [] cleanup :: rest => do
    if nonempty : cleanup.isEmpty = false then
      let first ← check scope depth body
      let last ← check scope depth cleanup
      let next ← check scope depth rest
      return ⟨.protect first.val last.val next.val,
        .finallyOnly nonempty first.property last.property next.property⟩
    else none
  | .try_ body [⟨some (.name name), none, handler⟩] otherwise cleanup :: rest => do
    let reference ← globalReference? scope name
    let first ← check scope depth body
    let caught ← check scope depth handler
    let exhausted ← check scope depth otherwise
    let last ← check scope depth cleanup
    let next ← check scope depth rest
    return ⟨.protect (.recover ⟨name, reference⟩ first.val caught.val exhausted.val .done) last.val next.val,
      .typedHandler reference first.property caught.property exhausted.property last.property next.property⟩
  | .pass :: rest => do
    let next ← check scope depth rest
    return ⟨next.val, .pass next.property⟩
  | .assignTargets [.name name] (.binary .sub left right) :: rest => do
    let binding ← globalReference? scope name
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    let next ← check scope depth rest
    return ⟨.step (.subtract ⟨name, binding⟩ lhs.val rhs.val) next.val,
      .subtract binding lhs.property rhs.property next.property⟩
  | .assignTargets [.name name] (.text points) :: rest => do
    let binding ← globalReference? scope name
    match checked : literalText? points with
    | none => none
    | some value =>
      let next ← check scope depth rest
      return ⟨.step (.assignText ⟨name, binding⟩ value) next.val,
        .assignText binding checked next.property⟩
  | .assignTargets [.name name] value :: rest => do
    let binding ← globalReference? scope name
    let checked ← (lowerOperand scope value).toOption
    let next ← check scope depth rest
    return ⟨.step (.assign ⟨name, binding⟩ checked.val) next.val, .assign binding checked.property next.property⟩
  | .augAssign name operator source :: rest => do
    let update ← update? scope (.augAssign name operator source)
    let next ← check scope depth rest
    return ⟨.step (.augment update.val.binding update.val.operator update.val.delta) next.val,
      .augment update.property next.property⟩
  | .expression (.callWith (.attribute (.name name) "append") [(.positional, source)]) :: rest => do
    if live : 0 < depth then
      let reference ← globalReference? scope name
      let argument ← (lowerOperand scope source).toOption
      let next ← check scope depth rest
      return ⟨.step (.appendInt ⟨name, reference⟩ argument.val) next.val,
        .appendInt live reference argument.property next.property⟩
    else none
  | .assert_ condition none :: rest => do
    let test ← checkTest scope condition
    let next ← check scope depth rest
    return ⟨.step (.assertion test.val) next.val, .assertion test.property next.property⟩
  | .if_ condition body otherwise :: rest => do
    let test ← checkTest scope condition
    let yes ← check scope depth body
    let no ← check scope depth otherwise
    let next ← check scope depth rest
    return ⟨.choose test.val yes.val no.val next.val, .branch test.property yes.property no.property next.property⟩
  | .for_ (.name name) (.tuple elements) body otherwise :: rest => do
    let binding ← globalReference? scope name
    let checked : {items // elements.mapM signedInt? = some items} ← match eq : elements.mapM signedInt? with
      | some items => some ⟨items, eq⟩
      | none => none
    if h : checked.val.length ≤ 8 ∧ depth < 2 then
      let code ← check scope (depth + 1) body
      let exhausted ← check scope depth otherwise
      let next ← check scope depth rest
      return ⟨.each ⟨name, binding⟩ checked.val code.val exhausted.val next.val,
        .each binding checked.property h.1 h.2 code.property exhausted.property next.property⟩
    else none
  | .while_ (.comparison left [(.gt, right)]) body otherwise :: rest => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    if bounded : depth < 2 then
      let code ← check scope (depth + 1) body
      let exhausted ← check scope depth otherwise
      let next ← check scope depth rest
      return ⟨.while_ (.intGreater false lhs.val rhs.val) code.val exhausted.val next.val,
        .while_ lhs.property rhs.property bounded code.property exhausted.property next.property⟩
    else none
  | .while_ (.comparison left [(.lt, right)]) body otherwise :: rest => do
    let lhs ← (lowerOperand scope left).toOption
    let rhs ← (lowerOperand scope right).toOption
    if bounded : depth < 2 then
      let code ← check scope (depth + 1) body
      let exhausted ← check scope depth otherwise
      let next ← check scope depth rest
      return ⟨.while_ (.intLT lhs.val rhs.val) code.val exhausted.val next.val,
        .whileLess lhs.property rhs.property bounded code.property exhausted.property next.property⟩
    else none
  | .while_ (.boolean true) body otherwise :: rest => do
    if bounded : depth < 2 then
      let code ← check scope (depth + 1) body
      let exhausted ← check scope depth otherwise
      let next ← check scope depth rest
      return ⟨.while_ (.operand (.boolean true)) code.val exhausted.val next.val,
        .whileTrue bounded code.property exhausted.property next.property⟩
    else none
  | _ => none
termination_by source => sizeOf source

def protected? (scope : Scope) : (source : Stmt) → Option {code // Checked scope 0 [source] code}
  | .try_ body handlers otherwise cleanup => check scope 0 [.try_ body handlers otherwise cleanup]
  | _ => none

/-- Receiver hints in the surrounding compiler may not be carried across
possible writes, including those in branches or exhaustion suites. -/
def mayWrite {scope : Scope} (name : Name) : Code scope → Bool
  | .step (.assign binding _) next | .step (.assignText binding _) next =>
    binding.val == name || mayWrite name next
  | .step (.subtract binding ..) next | .step (.augment binding ..) next =>
    binding.val == name || mayWrite name next
  | .step (.assertion _) next | .step (.raiseName _) next | .step (.appendInt ..) next => mayWrite name next
  | .choose _ yes no next => mayWrite name yes || mayWrite name no || mayWrite name next
  | .each binding _ body otherwise next =>
    binding.val == name || mayWrite name body || mayWrite name otherwise || mayWrite name next
  | .while_ _ body otherwise next => mayWrite name body || mayWrite name otherwise || mayWrite name next
  | .protect body cleanup next => mayWrite name body || mayWrite name cleanup || mayWrite name next
  | .recover _ body handler otherwise next =>
    mayWrite name body || mayWrite name handler || mayWrite name otherwise || mayWrite name next
  | .done | .break_ | .continue_ | .reraise => false

/-- Evaluate guards with the client's existing scalar projection. Both
operands of comparison are read before checking the pair of tags. -/
def Test.eval {scope : Scope} {value error : Type} (read : Operand scope → Except error value)
    (truth : value → Bool) (integer : value → Option Int) (text : value → Option Core.Text)
    (unsupported : error) : Test scope → Except error Bool
  | .operand expr => (read expr).map truth
  | .intLE left right => do
    let lhs ← read left
    let rhs ← read right
    match integer lhs, integer rhs with
    | some l, some r => return decide (l ≤ r)
    | _, _ => throw unsupported
  | .intLT left right => do
    let lhs ← read left
    let rhs ← read right
    match integer lhs, integer rhs with
    | some l, some r => return decide (l < r)
    | _, _ => throw unsupported
  | .residueEqual value divisor expected => do
    let actual ← read value
    let some number := integer actual | throw unsupported
    return decide (number % divisor = expected)
  | .intGreater orEqual left right => do
    let lhs ← read left
    let rhs ← read right
    match integer lhs, integer rhs with
    | some l, some r => return if orEqual then decide (r ≤ l) else decide (r < l)
    | _, _ => throw unsupported
  | .both left right => do
    if ← left.eval read truth integer text unsupported then right.eval read truth integer text unsupported
    else return false
  | .either left right => do
    if ← left.eval read truth integer text unsupported then return true
    else right.eval read truth integer text unsupported
  | .textEqual name reference literal => do
    let actual ← read (.read name reference)
    let some reached := text actual | throw unsupported
    if reached.points.length ≤ 128 then return decide (reached = literal) else throw unsupported

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor
