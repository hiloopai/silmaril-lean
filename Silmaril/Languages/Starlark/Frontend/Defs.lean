module

public import Silmaril.Languages.Starlark.Defs
public import Silmaril.Languages.Starlark.Frontend.InlineSuite.Defs
public import Silmaril.Languages.Starlark.Lists.Defs

/-! # Scalar Starlark source text

See `docs/projects/compilers/starlark-frontend.md` for the admitted grammar and diagnostics.
Resolution and denotation operate on the lowered `SourceStmt`.
-/

public section

namespace Silmaril.Languages.Starlark.Frontend

structure LocatedStmt (Stmt : Type := SourceStmt) where
  span : Span
  stmt : Stmt

structure ParsedModule where
  statements : List LocatedStmt

/-- A standalone scalar function whose body can be passed to `runFunctionBody`. -/
structure ParsedFunction where
  name : String
  parameters : List String
  span : Span
  body : List LocatedStmt

structure LocatedArgument where
  span : Span
  expr : SourceExpr

structure LocatedNamedArgument (Operand : Type := LocatedArgument) where
  nameSpan : Span
  name : String
  value : Operand

inductive CollectionDisplay (Operand : Type := LocatedArgument) where
  | sequence (isTuple : Bool) (elements : List Operand)
  | mapping (entries : List (LocatedNamedArgument Operand))

structure LocatedSpread (Operand : Type) where
  span : Span
  operand : Operand

/-- Groups in the source order prescribed by Starlark. -/
structure CallArguments (Operand : Type) where
  positional : List Operand := []
  named : List (LocatedNamedArgument Operand) := []
  star : Option (LocatedSpread Operand) := none
  starStar : Option (LocatedSpread Operand) := none

structure LocatedString where
  span : Span
  text : String

/-- Assignment patterns whose leaves are lexical names. -/
inductive TargetPattern where
  | name (span : Span) (text : String)
  | grouped (span : Span) (target : TargetPattern)
  | tuple (span : Span) (children : List TargetPattern)
  | list (span : Span) (children : List TargetPattern)

def TargetPattern.span : TargetPattern → Span
  | .name span _ | .grouped span _ | .tuple span _ | .list span _ => span

inductive ComprehensionHead (Operand : Type) where
  | list (element : Operand)
  | dict (key value : Operand)

inductive ComprehensionClause (Operand : Type) (Target : Type := TargetPattern ⊕ Operand) where
  | forIn (target : Target) (iterable : Operand)
  | filter (test : Operand)

structure LocatedParameterOf (Operand : Type) where
  span : Span
  name : String
  defaultValue : Option Operand
  nameSpan : Span := span

structure LocatedPositionalCollector where
  span : Span
  nameSpan : Span
  name : String

/-- The single-star boundary and the keyword-only formals after it. -/
structure LocatedKeywordOnlyOf (Operand : Type) where
  separator : Span
  parameters : List (LocatedParameterOf Operand)
  collector : Option LocatedPositionalCollector := none

structure LocatedKeywordCollector where
  span : Span
  separator : Span
  nameSpan : Span
  name : String

/-- Located expression trees for module calls and their supported compositions. -/
inductive CallOperand where
  | scalar (value : LocatedArgument)
  | display (span : Span) (display : CollectionDisplay CallOperand)
  | call (span : Span) (callee : CallOperand) (arguments : CallArguments CallOperand)
  | logical (span : Span) (op : LogicalOp) (left right : CallOperand)
  | group (span : Span) (body : CallOperand)
  | conditional (span : Span) (test yes no : CallOperand)
  | list (span : Span) (elements : List CallOperand)
  | tuple (span : Span) (elements : List CallOperand)
  | string (span : Span) (value : String)
  | bytes (span : Span) (payload : Array UInt8)
  | index (span : Span) (receiver subscript : CallOperand)
  | slice (span : Span) (receiver : CallOperand) (start stop stride : Option CallOperand)
  | compare (span : Span) (op : Lists.ComparisonOp) (left right : CallOperand)
  | negate (span : Span) (value : CallOperand)
  | scalarOp (span : Span) (op : Lists.ScalarOp) (operands : List CallOperand)
  | dict (span : Span) (entries : List (CallOperand × CallOperand))
  | comprehension (span : Span) (head : ComprehensionHead CallOperand)
      (target : TargetPattern ⊕ CallOperand) (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand))
  | lambda (span : Span) (parameters : List (LocatedParameterOf CallOperand))
      (keywordOnly : Option (LocatedKeywordOnlyOf CallOperand)) (kwargs : Option LocatedKeywordCollector)
      (body : CallOperand)

/-- Plain and decoded literals enter the same ordinary string expression. -/
@[expose] def Token.stringOperand? (token : Token) : Option CallOperand :=
  match token.kind with
  | .plainString value | .decodedString value => some (.string token.span value)
  | _ => none

@[expose] def Token.bytesOperand? (token : Token) : Option CallOperand :=
  match token.kind with
  | .decodedBytes payload => some (.bytes token.span payload)
  | _ => none

/-- Recognize a single quoted value followed by a named-definition parameter
boundary. The delimiter is not part of the value and is not consumed here. -/
@[expose] def Token.quotedDefault? (literal delimiter : Token) : Option CallOperand :=
  if delimiter.kind == .symbol "," || delimiter.kind == .symbol ")" then
    literal.stringOperand? <|> literal.bytesOperand?
  else none

abbrev LocatedCallArguments := CallArguments CallOperand

def CallOperand.span : CallOperand → Span
  | .scalar value => value.span
  | .display span _ | .call span .. | .logical span .. | .group span _ | .conditional span ..
  | .list span _ | .tuple span _ | .string span _ | .bytes span _ | .index span .. | .slice span .. => span
  | .compare span .. | .negate span _ | .scalarOp span .. | .dict span _ => span
  | .comprehension span .. | .lambda span .. => span

abbrev LocatedParameter := LocatedParameterOf CallOperand
abbrev LocatedKeywordOnly := LocatedKeywordOnlyOf CallOperand

abbrev LocatedParameter.span (p : LocatedParameter) := LocatedParameterOf.span p
abbrev LocatedParameter.name (p : LocatedParameter) := LocatedParameterOf.name p
abbrev LocatedParameter.defaultValue (p : LocatedParameter) := LocatedParameterOf.defaultValue p
abbrev LocatedParameter.nameSpan (p : LocatedParameter) := LocatedParameterOf.nameSpan p
abbrev LocatedKeywordOnly.separator (p : LocatedKeywordOnly) := LocatedKeywordOnlyOf.separator p
abbrev LocatedKeywordOnly.parameters (p : LocatedKeywordOnly) := LocatedKeywordOnlyOf.parameters p
abbrev LocatedKeywordOnly.collector (p : LocatedKeywordOnly) := LocatedKeywordOnlyOf.collector p

structure LocatedFunction (Stmt : Type := SourceStmt) where
  name : String
  parameters : List LocatedParameter
  span : Span
  body : List (LocatedStmt Stmt)
  keywordOnly : Option LocatedKeywordOnly := none
  kwargs : Option LocatedKeywordCollector := none

structure CallSpans where
  positional : List Span
  named : List (String × Span)
  star : Option Span
  starStar : Option Span

/-- Operand spans, in evaluation order, starting after the callee. -/
def CallSpans.ordered (spans : CallSpans) : List Span :=
  spans.positional ++ spans.named.map Prod.snd ++ spans.star.toList ++ spans.starStar.toList

/-- Named and spread spans include their argument introducers. -/
@[expose] def LocatedCallArguments.spans (arguments : LocatedCallArguments) : CallSpans :=
  ⟨arguments.positional.map CallOperand.span,
    arguments.named.map (fun item => (item.name, ⟨item.nameSpan.start, item.value.span.stop⟩)),
    arguments.star.map LocatedSpread.span, arguments.starStar.map LocatedSpread.span⟩

/-- A plain postfix field-store target, separate from a field read. The dot
and identifier locations come from their original tokens. -/
structure FieldStoreTarget where
  receiver : CallOperand
  dot : Span
  field : LocatedString

/-- Recognize only a final selector with its matching lexed name. A call,
index, slice, or tuple at the root is not a field store. -/
def FieldStoreTarget.ofSelector? (dot : Span) (field : LocatedString) : CallOperand → Option FieldStoreTarget
  | .scalarOp _ (.select selector) [receiver] =>
    if selector.name == field.text then some ⟨receiver, dot, field⟩ else none
  | _ => none

structure LocatedImport where
  exported : LocatedString
  localName : LocatedString

/-- Module function suites retain expressions with applications in tests and iterables. -/
inductive FunctionStmt where
  | scalar (stmt : SourceStmt)
  | returnCall (value : CallOperand)
  | assignCall (target : String) (value : CallOperand)
  | evalCall (value : CallOperand)
  | branch (test : CallOperand) (yes no : List (LocatedStmt FunctionStmt))
  | forIn (target : TargetPattern) (iterable : CallOperand) (body : List (LocatedStmt FunctionStmt))
  | breakLoop
  | continueLoop
  | assignTarget (target : TargetPattern) (value : CallOperand)
  | assignMixedTarget (target value : CallOperand)
  | setField (target : FieldStoreTarget) (value : CallOperand)
  | setIndex (receiver subscript value : CallOperand)
  | augmentIndex (op : AugmentedOp) (receiver subscript value : CallOperand)
  | augmentName (op : AugmentedOp) (name : String) (value : CallOperand)
  | forInMixed (target iterable : CallOperand) (body : List (LocatedStmt FunctionStmt))
  | define (fn : LocatedFunction FunctionStmt)

abbrev FunctionStmt.addIndex := FunctionStmt.augmentIndex .add

/-- The source forms consumed by the normalized module adapter. -/
inductive FileCommand where
  | simple (stmt : SourceStmt)
  | define (fn : LocatedFunction FunctionStmt)
  | assignDisplay (target : String) (display : CollectionDisplay)
  | assignCall (target : String) (value : CallOperand)
  | evalCall (value : CallOperand)
  | load (label : LocatedString) (imports : List LocatedImport)
  | assignTarget (target : TargetPattern) (value : CallOperand)
  | assignMixedTarget (target value : CallOperand)
  | setField (target : FieldStoreTarget) (value : CallOperand)
  | setIndex (receiver subscript value : CallOperand)
  | augmentIndex (op : AugmentedOp) (receiver subscript value : CallOperand)

structure LocatedFileCommand where
  span : Span
  command : FileCommand

private def sequence (statements : List LocatedStmt) : SourceStmt :=
  match statements.reverse with
  | [] => .pass
  | last :: preceding => preceding.foldl (fun rest first => .seq first.stmt rest) last.stmt

/-- Erase statement locations and compose the existing scalar AST in source order. -/
def ParsedModule.toSourceStmt (parsed : ParsedModule) : SourceStmt := sequence parsed.statements

/-- Lower the body in its function context, with parameters bound by the caller. -/
def ParsedFunction.toSourceStmt (parsed : ParsedFunction) : SourceStmt := sequence parsed.body

private structure Stream where
  remaining : List Token
  lastEnd : Position := {}
  allowUnboundFields : Bool := false
  allowQuotedDefaults : Bool := false
  allowListDefaults : Bool := false
  allowBareTupleValues : Bool := false
  /-- Set only when the last consumed postfix is a dot/name pair.
  Consuming any further token invalidates the pair. -/
  lastField : Option (Span × LocatedString) := none
  allowFieldStores : Bool := false

private def Stream.peek (s : Stream) : Token :=
  s.remaining.headD ⟨.eof, ⟨s.lastEnd, s.lastEnd⟩⟩

private def Stream.pop (s : Stream) : Stream :=
  let stop := match s.peek.kind with
    | .newline | .indent | .outdent | .eof => s.lastEnd
    | _ => s.peek.span.stop
  { s with remaining := s.remaining.drop 1, lastEnd := stop, lastField := none }

private def failAt {α : Type} (kind : DiagnosticKind) (s : Stream) : Except Diagnostic α :=
  .error ⟨kind, s.peek.span⟩

private def expect {α : Type} (description : String) (s : Stream) : Except Diagnostic α :=
  failAt (.expected description) s

private inductive Infix where
  | binary (priority : Nat) (op : BinaryOp)
  | comparison (op : Lists.ComparisonOp)
  | logical (op : LogicalOp)

private def Infix.priority : Infix → Nat
  | .logical .or => 1
  | .logical .and => 2
  | .comparison _ => 4
  | .binary p _ => p

private def infixOperator (s : Stream) : Option Infix :=
  match s.peek.kind with
  | .keyword "or" => some (.logical .or)
  | .keyword "and" => some (.logical .and)
  | .keyword "in" => some (.comparison .mem)
  | .keyword "not" =>
    if s.pop.peek.kind = .keyword "in" then some (.comparison .notMem) else none
  | .symbol "==" => some (.comparison .eq)
  | .symbol "!=" => some (.comparison .ne)
  | .symbol "<" => some (.comparison (.ordered .lt))
  | .symbol "<=" => some (.comparison (.ordered .le))
  | .symbol ">" => some (.comparison (.ordered .gt))
  | .symbol ">=" => some (.comparison (.ordered .ge))
  | .symbol "|" => some (.binary 5 .bitOr)
  | .symbol "^" => some (.binary 6 .bitXor)
  | .symbol "&" => some (.binary 7 .bitAnd)
  | .symbol "<<" => some (.binary 8 .shiftLeft)
  | .symbol ">>" => some (.binary 8 .shiftRight)
  | .symbol "+" => some (.binary 9 .add)
  | .symbol "-" => some (.binary 9 .sub)
  | .symbol "*" => some (.binary 10 .mul)
  | .symbol "/" => some (.binary 10 .div)
  | .symbol "//" => some (.binary 10 .floorDiv)
  | .symbol "%" => some (.binary 10 .mod)
  | _ => none

private def parseDisplayItems {α : Type} (item : Stream → Except Diagnostic (α × Stream))
    (closing : String) : Nat → Stream → List α → Except Diagnostic (List α × Stream)
  | 0, s, _ => failAt .exhausted s
  | fuel + 1, s, items => do
    if s.peek.kind = .symbol closing then return (items.reverse, s.pop)
    let (value, rest) ← item s
    let items := value :: items
    if rest.peek.kind = .symbol "," then parseDisplayItems item closing fuel rest.pop items
    else if rest.peek.kind = .symbol closing then return (items.reverse, rest.pop)
    else expect s!"',' or '{closing}'" rest

private structure ExprGrammar (Expr : Type) where
  scalar : LocatedArgument → Expr
  unary : Span → UnaryOp → Expr → Expr
  binary : Span → BinaryOp → Expr → Expr → Expr
  grouped : Span → Expr → Expr
  logical : Span → LogicalOp → Expr → Expr → Expr
  conditional : Span → Expr → Expr → Expr → Expr
  compare : Span → Lists.ComparisonOp → Expr → Expr → Option Expr
  negate : Span → Expr → Expr
  tuple : Option (Span → List Expr → Expr) := none
  atom : Nat → Stream → Except Diagnostic (Option (Expr × Stream)) := fun _ _ => pure none
  suffix : Stream → Expr → Stream → Except Diagnostic (Expr × Stream) :=
    fun _ value rest => pure (value, rest)

private def scalarGrammar : ExprGrammar SourceExpr :=
  { scalar := LocatedArgument.expr
    unary := fun _ => .unary
    binary := fun _ => .binary
    grouped := fun _ expr => expr
    logical := fun _ => .logical
    conditional := fun _ => .conditional
    compare := fun _ op left right =>
      match op with
      | .eq => some (.binary .eq left right)
      | .ne => some (.binary .ne left right)
      | .ordered order => some (.binary order.binaryOp left right)
      | .mem | .notMem => none
    negate := fun _ => .unary .not }

private def scalarAtom : TokenKind → Option SourceExpr
  | .name name => some (.read name)
  | .integer value => some (.int (Int.ofNat value))
  | .float bits => some (.float bits)
  | _ => none

-- Binding powers, from weakest to strongest, are conditional, or, and, not,
-- comparison, bitwise or, xor, and, shifts, additive, multiplicative and unary.
-- Applications bind before the infix loop. Grouping and tuple syntax share
-- the opening parse.
mutual

private def parseExprWith {Expr : Type} (grammar : ExprGrammar Expr) :
    Nat → Nat → Stream → Except Diagnostic (Expr × Stream)
  | 0, _, s => failAt .exhausted s
  | fuel + 1, minimum, s => do
    let next := s.pop
    let scalar (value : SourceExpr) (rest : Stream) :=
      (grammar.scalar ⟨⟨s.peek.span.start, rest.lastEnd⟩, value⟩, rest)
    let special ← grammar.atom minimum s
    let atom := special.orElse fun () => (scalarAtom s.peek.kind).map (fun value => scalar value next)
    let (left, rest) ← match atom with
      | some parsed => pure parsed
      | none =>
        match s.peek.kind with
        | .symbol "(" => do
          if next.peek.kind = .symbol ")" then
            let some tuple := grammar.tuple | failAt (.unsupported .tuple) s
            let rest := next.pop
            pure (tuple ⟨s.peek.span.start, rest.lastEnd⟩ [], rest)
          else
            let (expr, close) ← parseExprWith grammar fuel 0 next
            match close.peek.kind with
            | .symbol ")" =>
              let rest := close.pop
              pure (grammar.grouped ⟨s.peek.span.start, rest.lastEnd⟩ expr, rest)
            | .symbol "," =>
              let some tuple := grammar.tuple | failAt (.unsupported .tuple) close
              let (elements, rest) ← parseDisplayItems (parseExprWith grammar fuel 0) ")" fuel close.pop [expr]
              pure (tuple ⟨s.peek.span.start, rest.lastEnd⟩ elements, rest)
            | _ => expect "')'" close
        | .symbol "+" | .symbol "-" | .symbol "~" => do
          let op := match s.peek.kind with
            | .symbol "+" => UnaryOp.positive
            | .symbol "-" => .negative
            | _ => .complement
          let (arg, rest) ← parseExprWith grammar fuel 11 next
          pure (grammar.unary ⟨s.peek.span.start, rest.lastEnd⟩ op arg, rest)
        | .keyword "not" => do
          unless minimum ≤ 3 do return ← expect "an expression" s
          let (arg, rest) ← parseExprWith grammar fuel 3 next
          pure (grammar.negate ⟨s.peek.span.start, rest.lastEnd⟩ arg, rest)
        | .keyword "lambda" =>
          if minimum == 0 then failAt (.unsupported .lambda) s else expect "an expression" s
        | .symbol "[" | .symbol "{" => failAt (.unsupported .collection) s
        | .plainString _ | .decodedString _ | .decodedBytes _ => failAt (.unsupported .quotedLiteral) s
        | .outside feature => failAt (.unsupported feature) s
        | _ => expect "an expression" s
    let (left, rest) ← grammar.suffix s left rest
    parseInfixWith grammar fuel minimum false s.peek.span.start left rest

private def parseInfixWith {Expr : Type} (grammar : ExprGrammar Expr) :
    Nat → Nat → Bool → Position → Expr → Stream → Except Diagnostic (Expr × Stream)
  | 0, _, _, _, _, s => failAt .exhausted s
  | fuel + 1, minimum, compared, start, left, s => do
    if let some op := infixOperator s then
      if op.priority < minimum then return (left, s)
      let next := s.pop
      match op with
      | .comparison op =>
        if compared then return ← failAt .chainedComparison s
        let rightStart := match op with
          | .notMem => next.pop
          | _ => next
        let (right, rest) ← parseExprWith grammar fuel 5 rightStart
        let some value := grammar.compare ⟨start, rest.lastEnd⟩ op left right
          | return ← failAt (.unsupported .operator) s
        parseInfixWith grammar fuel minimum true start value rest
      | .binary p op =>
        let (right, rest) ← parseExprWith grammar fuel (p + 1) next
        let value := grammar.binary ⟨start, rest.lastEnd⟩ op left right
        parseInfixWith grammar fuel minimum compared start value rest
      | .logical op =>
        let p := (Infix.logical op).priority
        let (right, rest) ← parseExprWith grammar fuel (p + 1) next
        let value := grammar.logical ⟨start, rest.lastEnd⟩ op left right
        parseInfixWith grammar fuel minimum false start value rest
    else match s.peek.kind with
    | .keyword "if" =>
      if minimum != 0 then return (left, s)
      let (test, afterTest) ← parseExprWith grammar fuel 1 s.pop
      unless afterTest.peek.kind = .keyword "else" do return ← expect "'else'" afterTest
      let (no, rest) ← parseExprWith grammar fuel 0 afterTest.pop
      return (grammar.conditional ⟨start, rest.lastEnd⟩ test left no, rest)
    | .keyword "not" => expect "'in' after 'not'" s.pop
    | .symbol "(" => failAt (.unsupported .call) s
    | .symbol "[" => failAt (.unsupported .subscript) s
    | .symbol "." => failAt (.unsupported .attribute) s
    | _ => return (left, s)

end

private def parseExpr : Nat → Nat → Stream → Except Diagnostic (SourceExpr × Stream) :=
  parseExprWith scalarGrammar

private def parseSmallStmt (exprFuel : Nat) (inFunction : Bool) (s : Stream) :
    Except Diagnostic (SourceStmt × Stream) := do
  match s.peek.kind with
  | .indent => failAt .unexpectedIndent s
  | .keyword "load" =>
    if inFunction then failAt .loadInFunction s else failAt (.unsupported .loadStatement) s
  | .keyword "break" | .keyword "continue" => failAt (.unsupported .functionControl) s
  | .keyword "return" =>
    unless inFunction do return ← failAt .topLevelReturn s
    let next := s.pop
    match next.peek.kind with
    | .newline | .eof | .symbol ";" => return (.ret none, next)
    | _ =>
      let (value, rest) ← parseExpr exprFuel 0 next
      if rest.peek.kind = .symbol "," then failAt (.unsupported .tuple) rest
      else return (.ret (some value), rest)
  | .keyword "pass" => return (.pass, s.pop)
  | _ =>
    let (left, rest) ← parseExpr exprFuel 0 s
    match rest.peek.kind with
    | .symbol "=" =>
      let .read name := left
        | .error ⟨.invalidAssignmentTarget, ⟨s.peek.span.start, rest.lastEnd⟩⟩
      let (right, rest) ← parseExpr exprFuel 0 rest.pop
      if rest.peek.kind = .symbol "," then failAt (.unsupported .tuple) rest
      else return (.assign name right, rest)
    | .symbol "+=" | .symbol "-=" | .symbol "*=" | .symbol "/=" | .symbol "//=" | .symbol "%="
    | .symbol "&=" | .symbol "|=" | .symbol "^=" | .symbol "<<=" | .symbol ">>=" =>
      failAt (.unsupported .augmentedAssignment) rest
    | .symbol "," => failAt (.unsupported .tuple) rest
    | _ => return (.eval left, rest)

private def consumeSymbol (symbol : String) (s : Stream) : Except Diagnostic Stream :=
  if s.peek.kind = .symbol symbol then .ok s.pop else expect s!"'{symbol}'" s

private def finishSmallStmt (s : Stream) : Except Diagnostic (Bool × Stream) :=
  match s.peek.kind with
  | .eof => .ok (true, s)
  | .newline => .ok (true, s.pop)
  | .symbol ";" => .ok (false, s.pop)
  | _ => expect "a semicolon or end of line" s

private def parseTargetAtom : Nat → Stream → Except Diagnostic (TargetPattern × Stream)
  | 0, s => failAt .exhausted s
  | fuel + 1, s => do
    let spanTo (rest : Stream) : Span := ⟨s.peek.span.start, rest.lastEnd⟩
    let next := s.pop
    let (pattern, rest) : TargetPattern × Stream ← match s.peek.kind with
      | .name name => pure (.name s.peek.span name, next)
      | .symbol "[" => do
        let (children, rest) ← parseDisplayItems (parseTargetAtom fuel) "]" fuel next []
        return (.list (spanTo rest) children, rest)
      | .symbol "(" => do
        if next.peek.kind = .symbol ")" then
          return (.tuple (spanTo next.pop) [], next.pop)
        let (first, rest) ← parseTargetAtom fuel next
        if rest.peek.kind = .symbol "," then
          let (children, rest) ← parseDisplayItems (parseTargetAtom fuel) ")" fuel rest.pop [first]
          return (.tuple (spanTo rest) children, rest)
        let rest ← consumeSymbol ")" rest
        return (.grouped (spanTo rest) first, rest)
      | _ => expect "a loop target pattern" s
    match rest.peek.kind with
    | .symbol "." => failAt (.unsupported .attribute) rest
    | .symbol "[" => failAt (.unsupported .subscript) rest
    | _ => return (pattern, rest)

/-- Parse the tail of a bare comma list. Each comma requires another item. -/
private def parseBareCommaTail {α : Type} (item : Stream → Except Diagnostic (α × Stream)) :
    Nat → Stream → List α → Except Diagnostic (List α × Stream)
  | 0, s, _ => failAt .exhausted s
  | fuel + 1, s, accumulated => do
    let (value, rest) ← item s
    let accumulated := value :: accumulated
    if rest.peek.kind = .symbol "," then parseBareCommaTail item fuel rest.pop accumulated
    else return (accumulated.reverse, rest)

private def parseTargetPattern (fuel : Nat) (s : Stream) : Except Diagnostic (TargetPattern × Stream) := do
  let (first, rest) ← parseTargetAtom fuel s
  if rest.peek.kind = .symbol "," then
    let (children, rest) ← parseBareCommaTail (parseTargetAtom fuel) fuel rest.pop [first]
    return (.tuple ⟨s.peek.span.start, rest.lastEnd⟩ children, rest)
  return (first, rest)

private def parseNameForTarget {Operand : Type} (fuel : Nat) (s : Stream) :
    Except Diagnostic ((TargetPattern ⊕ Operand) × Stream) := do
  let (target, marker) ← parseTargetPattern fuel s
  unless marker.peek.kind == .keyword "in" do return ← expect "'in'" marker
  return (.inl target, marker)

private def parseName (s : Stream) : Except Diagnostic (String × Stream) :=
  match s.peek.kind with
  | .name name => .ok (name, s.pop)
  | .outside .nonAsciiName => failAt (.unsupported .nonAsciiName) s
  | _ => expect "a name" s

private abbrev DefaultParser := Nat → Stream → Except Diagnostic (CallOperand × Stream)

private def hasParameter (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (name : String) : Bool :=
  let sameName := fun (parameter : LocatedParameter) => parameter.name == name
  positional.any sameName || keywordOnly.any (fun group =>
    group.parameters.any sameName || group.collector.any (fun collector => collector.name == name))

private def finishParameters (positional : List LocatedParameter) (keywordOnly : Option LocatedKeywordOnly)
    (kwargs : Option LocatedKeywordCollector) (rest : Stream) :
    Except Diagnostic (List LocatedParameter × Option LocatedKeywordOnly × Option LocatedKeywordCollector × Stream) := do
  if let some group := keywordOnly then
    if group.collector.isNone && group.parameters.isEmpty then
      return ← .error ⟨.expected "a keyword-only parameter after '*'", group.separator⟩
  return (positional.reverse,
    keywordOnly.map (fun group => { group with parameters := group.parameters.reverse }), kwargs, rest)

private def parseParameters (exprFuel : Nat) (parseDefault : Option DefaultParser) (closing : String) :
    Nat → Stream → List LocatedParameter → Option LocatedKeywordOnly →
      Except Diagnostic (List LocatedParameter × Option LocatedKeywordOnly × Option LocatedKeywordCollector × Stream)
  | 0, s, _, _ => failAt .exhausted s
  | fuel + 1, s, positional, keywordOnly => do
    if s.peek.kind = .symbol closing then return ← finishParameters positional keywordOnly none s.pop
    match s.peek.kind with
    | .symbol "*" =>
      unless parseDefault.isSome do return ← failAt (.unsupported .parameters) s
      if keywordOnly.isSome then return ← expect "a single '*' parameter boundary" s
      let next := s.pop
      let (collector, rest) ← match next.peek.kind with
        | .name _ | .outside .nonAsciiName => do
          let (name, rest) ← parseName next
          if positional.any (fun parameter => parameter.name == name) then
            return ← failAt (.duplicateParameter name) next
          pure (some ⟨⟨s.peek.span.start, rest.lastEnd⟩, next.peek.span, name⟩, rest)
        | _ => pure (none, next)
      let group : LocatedKeywordOnly := ⟨s.peek.span, [], collector⟩
      if rest.peek.kind = .symbol "," then
        parseParameters exprFuel parseDefault closing fuel rest.pop positional (some group)
      else if rest.peek.kind = .symbol closing then
        parseParameters exprFuel parseDefault closing fuel rest positional (some group)
      else expect (if collector.isSome then s!"',' or '{closing}'" else "',' after '*'") rest
    | .symbol "**" =>
      unless parseDefault.isSome do return ← failAt (.unsupported .parameters) s
      let next := s.pop
      let (name, rest) ← parseName next
      if hasParameter positional keywordOnly name then
        return ← failAt (.duplicateParameter name) next
      let kwargs := ⟨⟨s.peek.span.start, rest.lastEnd⟩, s.peek.span, next.peek.span, name⟩
      let close ← if rest.peek.kind = .symbol "," then pure rest.pop
        else if rest.peek.kind = .symbol closing then pure rest else expect s!"',' or '{closing}'" rest
      unless close.peek.kind = .symbol closing do return ← expect s!"'{closing}' after keyword collector" close
      finishParameters positional keywordOnly (some kwargs) close.pop
    | _ =>
      let (name, rest) ← parseName s
      if hasParameter positional keywordOnly name then
        return ← failAt (.duplicateParameter name) s
      let (value, rest) ← if rest.peek.kind = .symbol "=" then do
          let some parse := parseDefault | failAt (.unsupported .parameters) rest
          let (expr, rest) ← parse exprFuel rest.pop
          pure (some expr, rest)
        else pure (none, rest)
      let parameter := ⟨⟨s.peek.span.start, rest.lastEnd⟩, name, value, s.peek.span⟩
      let next ← if rest.peek.kind = .symbol "," then pure rest.pop
        else if rest.peek.kind = .symbol closing then pure rest else expect s!"',' or '{closing}'" rest
      match keywordOnly with
      | none => parseParameters exprFuel parseDefault closing fuel next (parameter :: positional) none
      | some group =>
        parseParameters exprFuel parseDefault closing fuel next positional
          (some { group with parameters := parameter :: group.parameters })

private structure SuiteGrammar (Stmt Test : Type) where
  small : Nat → Bool → Stream → Except Diagnostic (Stmt × Stream)
  test : Nat → Stream → Except Diagnostic (Test × Stream)
  branch : Test → List (LocatedStmt Stmt) → List (LocatedStmt Stmt) → Stmt
  iterable : Nat → Stream → Except Diagnostic (Test × Stream) := test
  loopTarget : Nat → Stream → Except Diagnostic ((TargetPattern ⊕ Test) × Stream) := parseNameForTarget
  forIn : Option ((TargetPattern ⊕ Test) → Test → List (LocatedStmt Stmt) → Stmt) := none
  breakLoop : Option Stmt := none
  continueLoop : Option Stmt := none
  define : Option (LocatedFunction Stmt → Stmt) := none
  defaultValue : Option DefaultParser := none
  inlineSuite : Bool := false

private def parseLocatedSmall {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test)
    (exprFuel : Nat) (inFunction loopControl : Bool) (start : Stream) :
    Except Diagnostic (LocatedStmt Stmt × Stream) := do
  -- Recognize control tokens here; the resolver checks whether a loop encloses them.
  let control := if !loopControl then none else
    match start.peek.kind with
    | .keyword "break" => grammar.breakLoop
    | .keyword "continue" => grammar.continueLoop
    | _ => none
  let (stmt, rest) ← match control with
    | some stmt => pure (stmt, start.pop)
    | none => grammar.small exprFuel inFunction start
  return (⟨⟨start.peek.span.start, rest.lastEnd⟩, stmt⟩, rest)

-- A logical line, not a slice of physical source: quoted semicolons and
-- newlines within delimiters have already been handled by the lexer.
private def parseInlineSuite {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test)
    (exprFuel : Nat) (loopControl : Bool) (s : Stream) : Except Diagnostic (List (LocatedStmt Stmt) × Stream) :=
  InlineSuite.parse {
    small := fun start =>
      match start.peek.kind with
      | .keyword "def" | .keyword "if" | .keyword "for" | .keyword "elif" | .keyword "else" =>
        failAt (.unsupported .inlineSuite) start
      | _ => parseLocatedSmall grammar exprFuel true loopControl start
    tokens := Stream.remaining
    resume := fun reached tail => { reached with remaining := tail }
    point := fun start => start.peek.span
  } exprFuel s

private def scalarSuite : SuiteGrammar SourceStmt SourceExpr :=
  { small := parseSmallStmt, test := fun fuel => parseExpr fuel 0,
    branch := fun test yes no => .branch test (sequence yes) (sequence no) }

-- The block loop consumes one statement or newline per iteration. Each descent
-- into a compound suite consumes the heading and its layout tokens.
mutual

private def parseBlock {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test) (exprFuel : Nat) (inFunction : Bool) :
    Nat → Bool → Stream → List (LocatedStmt Stmt) → Except Diagnostic (List (LocatedStmt Stmt) × Stream)
  | 0, _, s, _ => failAt .exhausted s
  | fuel + 1, lineStart, s, statements => do
    match s.peek.kind with
    | .eof | .outdent => return (statements.reverse, s)
    | .newline => parseBlock grammar exprFuel inFunction fuel true s.pop statements
    | .keyword "def" =>
      unless lineStart do return ← expect "a simple statement" s
      let some define := grammar.define | failAt (.unsupported .compoundStatement) s
      unless inFunction do return ← failAt (.unsupported .compoundStatement) s
      let (fn, rest) ← parseFunctionAt grammar exprFuel fuel s
      parseBlock grammar exprFuel inFunction fuel true rest (⟨fn.span, define fn⟩ :: statements)
    | .keyword "for" =>
      unless lineStart do return ← expect "a simple statement" s
      let some loop := grammar.forIn | failAt (.unsupported .compoundStatement) s
      unless inFunction do return ← failAt (.unsupported .compoundStatement) s
      let (target, marker) ← grammar.loopTarget exprFuel s.pop
      let (iterable, afterIterable) ← grammar.iterable exprFuel marker.pop
      let (body, rest) ← parseSuite grammar exprFuel true fuel (← consumeSymbol ":" afterIterable)
      let located := ⟨⟨s.peek.span.start, rest.lastEnd⟩, loop target iterable body⟩
      parseBlock grammar exprFuel inFunction fuel true rest (located :: statements)
    | .keyword "if" =>
      unless lineStart do return ← expect "a simple statement" s
      unless inFunction do return ← failAt .topLevelIf s
      let (stmt, rest) ← parseBranch grammar exprFuel fuel s
      let located := ⟨⟨s.peek.span.start, rest.lastEnd⟩, stmt⟩
      parseBlock grammar exprFuel inFunction fuel true rest (located :: statements)
    | _ =>
      let (stmt, rest) ← parseLocatedSmall grammar exprFuel inFunction true s
      let (lineStart, next) ← finishSmallStmt rest
      parseBlock grammar exprFuel inFunction fuel lineStart next (stmt :: statements)

private def parseSuite {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test) (exprFuel : Nat)
    (loopControl : Bool) :
    Nat → Stream → Except Diagnostic (List (LocatedStmt Stmt) × Stream)
  | 0, s => failAt .exhausted s
  | fuel + 1, s => do
    match s.peek.kind with
    | .eof => failAt .expectedIndentedSuite s
    | .newline =>
      let next := s.pop
      unless next.peek.kind = .indent do return ← failAt .expectedIndentedSuite next
      let (body, rest) ← parseBlock grammar exprFuel true fuel true next.pop []
      if body.isEmpty then return ← failAt .expectedIndentedSuite rest
      unless rest.peek.kind = .outdent do return ← expect "an outdent" rest
      return (body, rest.pop)
    | _ =>
      if grammar.inlineSuite then parseInlineSuite grammar exprFuel loopControl s
      else failAt (.unsupported .inlineSuite) s

private def parseBranch {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test) (exprFuel : Nat) :
    Nat → Stream → Except Diagnostic (Stmt × Stream)
  | 0, s => failAt .exhausted s
  | fuel + 1, s => do
    let (test, afterTest) ← grammar.test exprFuel s.pop
    let (yes, rest) ← parseSuite grammar exprFuel true fuel (← consumeSymbol ":" afterTest)
    let (no, rest) ← match InlineSuite.armAfter rest.peek.kind with
      | .elifArm => do
        let (stmt, afterElif) ← parseBranch grammar exprFuel fuel rest
        pure ([⟨⟨rest.peek.span.start, afterElif.lastEnd⟩, stmt⟩], afterElif)
      | .elseArm => parseSuite grammar exprFuel true fuel (← consumeSymbol ":" rest.pop)
      | .none => pure ([], rest)
    return (grammar.branch test yes no, rest)

private def parseFunctionAt {Stmt Test : Type} (grammar : SuiteGrammar Stmt Test) (exprFuel : Nat) :
    Nat → Stream → Except Diagnostic (LocatedFunction Stmt × Stream)
  | 0, s => failAt .exhausted s
  | fuel + 1, s => do
    unless s.peek.kind = .keyword "def" do return ← expect "'def'" s
    let (name, rest) ← parseName s.pop
    let (parameters, keywordOnly, kwargs, rest) ←
      parseParameters exprFuel grammar.defaultValue ")" exprFuel (← consumeSymbol "(" rest) [] none
    let (body, rest) ← parseSuite grammar exprFuel false fuel (← consumeSymbol ":" rest)
    return (⟨name, parameters, ⟨s.peek.span.start, rest.lastEnd⟩, body, keywordOnly, kwargs⟩, rest)

end

private def parserFuel (tokens : List Token) : Nat := 2 * tokens.length + 2

private def parseModuleTokens (tokens : List Token) : Except Diagnostic ParsedModule := do
  let fuel := parserFuel tokens
  let (statements, rest) ← parseBlock scalarSuite fuel false fuel true { remaining := tokens } []
  unless rest.peek.kind = .eof do return ← expect "end of file" rest
  return ⟨statements⟩

/-- Parse decoded scalar module text, retaining top-level statement spans. -/
def parseModuleWith (profile : IdentifierProfile) (source : String) : Except Diagnostic ParsedModule := do
  parseModuleTokens (← lexWith profile source)

def parseModule (source : String) : Except Diagnostic ParsedModule := parseModuleWith .legacy source

/-- Parse original UTF-8 file bytes with the same spans and grammar. -/
def parseModuleUtf8With (profile : IdentifierProfile) (source : ByteArray) : Except Diagnostic ParsedModule := do
  parseModuleTokens (← lexUtf8With profile source)

def parseModuleUtf8 (source : ByteArray) : Except Diagnostic ParsedModule := parseModuleUtf8With .legacy source

private def parseLocatedExpr (exprFuel : Nat) (s : Stream) :
    Except Diagnostic (LocatedArgument × Stream) := do
  let (expr, rest) ← parseExpr exprFuel 0 s
  return (⟨⟨s.peek.span.start, rest.lastEnd⟩, expr⟩, rest)

private def parseFunctionTokens (tokens : List Token) : Except Diagnostic ParsedFunction := do
  let fuel := parserFuel tokens
  let (fn, rest) ← parseFunctionAt scalarSuite fuel (fuel + 1) { remaining := tokens }
  unless rest.peek.kind = .eof do return ← failAt (.unsupported .functionFile) rest
  return ⟨fn.name, fn.parameters.map LocatedParameterOf.name, fn.span, fn.body⟩

/-- Parse a file containing one scalar function with an indented body. -/
def parseFunctionWith (profile : IdentifierProfile) (source : String) : Except Diagnostic ParsedFunction := do
  parseFunctionTokens (← lexWith profile source)

def parseFunction (source : String) : Except Diagnostic ParsedFunction := parseFunctionWith .legacy source

/-- Parse a standalone function from original UTF-8 file bytes. -/
def parseFunctionUtf8With (profile : IdentifierProfile) (source : ByteArray) : Except Diagnostic ParsedFunction := do
  parseFunctionTokens (← lexUtf8With profile source)

def parseFunctionUtf8 (source : ByteArray) : Except Diagnostic ParsedFunction := parseFunctionUtf8With .legacy source

private def hasExprSuffix (s : Stream) : Bool :=
  (infixOperator s).isSome || match s.peek.kind with
    | .keyword "if" | .symbol "(" | .symbol "[" | .symbol "." | .symbol ","
    | _ => false

private def moduleExpressionGrammar : ExprGrammar CallOperand where
  scalar := .scalar
  unary span op arg :=
    match op, arg with
    | .positive, .scalar ⟨_, .int value⟩ | .negative, .scalar ⟨_, .int value⟩ =>
      .scalar ⟨span, .unary op (.int value)⟩
    | _, value => .scalarOp span (.unary op) [value]
  binary span op left right := .scalarOp span (.binary op) [left, right]
  grouped span
    | .scalar value => .scalar ⟨span, value.expr⟩
    | value => .group span value
  logical span op left right :=
    match left, right with
    | .scalar lhs, .scalar rhs => .scalar ⟨span, .logical op lhs.expr rhs.expr⟩
    | _, _ => .logical span op left right
  conditional span test yes no :=
    match test, yes, no with
    | .scalar condition, .scalar consequent, .scalar alternative =>
      .scalar ⟨span, .conditional condition.expr consequent.expr alternative.expr⟩
    | _, _, _ => .conditional span test yes no
  compare span op left right := some (.compare span op left right)
  negate := .negate
  tuple := some .tuple

private def callableSuffixHead : CallOperand → Bool
  | .index .. | .slice .. | .scalarOp _ (.select _) _ | .lambda .. => true
  | .group _ body => callableSuffixHead body
  | _ => false

private def parseSliceBound (operand : Stream → Except Diagnostic (CallOperand × Stream))
    (s : Stream) : Except Diagnostic (Option CallOperand × Stream) := do
  match s.peek.kind with
  | .symbol ":" | .symbol "]" => return (none, s)
  | _ =>
    let (value, rest) ← operand s
    return (some value, rest)

private def parseAssignmentValue (operand : Stream → Except Diagnostic (CallOperand × Stream))
    (fuel : Nat) (s : Stream) : Except Diagnostic (CallOperand × Stream) := do
  let (first, rest) ← operand s
  if rest.peek.kind = .symbol "," then
    let (elements, rest) ← parseBareCommaTail operand fuel rest.pop [first]
    return (.tuple ⟨s.peek.span.start, rest.lastEnd⟩ elements, rest)
  return (first, rest)

-- A compound assignment can contain subscript leaves. The simple target
-- and name-only pattern parsers retain their own paths.
private def assignmentPatternHasIndex (inside : Bool) : CallOperand → Option Bool
  | .group _ target => assignmentPatternHasIndex inside target
  | .list _ children | .tuple _ children => do
    let indexed ← children.attach.mapM fun ⟨child, member⟩ => do
      have := List.sizeOf_lt_of_mem member
      assignmentPatternHasIndex true child
    return indexed.any id
  | .scalar ⟨_, .read _⟩ => if inside then some false else none
  | .index .. => if inside then some true else none
  | _ => none
termination_by target => sizeOf target
decreasing_by all_goals (simp_wf <;> omega)

private def parseForTarget (operand : Stream → Except Diagnostic (CallOperand × Stream))
    (fuel : Nat) (s : Stream) : Except Diagnostic ((TargetPattern ⊕ CallOperand) × Stream) := do
  let ordinary := parseNameForTarget fuel s
  if ordinary.isOk then return ← ordinary
  if let .ok (target, marker) := parseAssignmentValue operand fuel s then
    if marker.peek.kind == .keyword "in" && assignmentPatternHasIndex true target == some true then
      return (.inr target, marker)
  ordinary

private def parseComprehensionFor (operand targetOperand : Stream → Except Diagnostic (CallOperand × Stream))
    (fuel : Nat) (s : Stream) : Except Diagnostic ((TargetPattern ⊕ CallOperand) × CallOperand × Stream) := do
  let (target, marker) ← parseForTarget targetOperand fuel s.pop
  let (iterable, rest) ← operand marker.pop
  return (target, iterable, rest)

private def parseComprehensionTail (operand targetOperand : Stream → Except Diagnostic (CallOperand × Stream))
    (closing : String) : Nat → Stream → Except Diagnostic (List (ComprehensionClause CallOperand) × Stream)
  | 0, s => failAt .exhausted s
  | fuel + 1, s => do
    match s.peek.kind with
    | .keyword "for" =>
      let (target, iterable, next) ← parseComprehensionFor operand targetOperand fuel s
      let (clauses, rest) ← parseComprehensionTail operand targetOperand closing fuel next
      return (.forIn target iterable :: clauses, rest)
    | .keyword "if" =>
      let (test, next) ← operand s.pop
      let (clauses, rest) ← parseComprehensionTail operand targetOperand closing fuel next
      return (.filter test :: clauses, rest)
    | .symbol symbol =>
      if symbol == closing then return ([], s.pop)
      else expect s!"'{closing}', 'for' or 'if'" s
    | _ => expect s!"'{closing}', 'for' or 'if'" s

private def parseCollectionOperand {Item : Type}
    (item : Stream → Except Diagnostic (Item × Stream))
    (clauseOperand targetOperand : Stream → Except Diagnostic (CallOperand × Stream))
    (display : Span → List Item → CallOperand) (compHead : Item → ComprehensionHead CallOperand)
    (closing : String) (fuel : Nat) (s : Stream) : Except Diagnostic (CallOperand × Stream) := do
  let fuel + 1 := fuel | failAt .exhausted s.pop
  let spanTo (rest : Stream) : Span := ⟨s.peek.span.start, rest.lastEnd⟩
  if s.pop.peek.kind = .symbol closing then
    let rest := s.pop.pop
    return (display (spanTo rest) [], rest)
  let (first, next) ← item s.pop
  match next.peek.kind with
  | .keyword "for" =>
    let (target, iterable, next) ← parseComprehensionFor clauseOperand targetOperand fuel next
    let (clauses, rest) ← parseComprehensionTail clauseOperand targetOperand closing fuel next
    return (.comprehension (spanTo rest) (compHead first) target iterable clauses, rest)
  | .symbol "," =>
    let (items, rest) ← parseDisplayItems item closing fuel next.pop [first]
    return (display (spanTo rest) items, rest)
  | _ =>
    if next.peek.kind = .symbol closing then return (display (spanTo next.pop) [first], next.pop)
    else expect s!"',' or '{closing}'" next

-- Each suffix wraps the accumulated expression as its receiver or callee.
mutual

private def parsePostfix (exprFuel : Nat) :
    Nat → Bool → CallOperand → Stream → Except Diagnostic (CallOperand × Stream)
  | 0, _, _, s => failAt .exhausted s
  | fuel + 1, canCall, head, s =>
    match s.peek.kind with
    | .symbol "(" => do
      unless canCall do return (head, s)
      let (arguments, rest) ← parseCallArguments exprFuel fuel s.pop {}
      parsePostfix exprFuel fuel true (.call ⟨head.span.start, rest.lastEnd⟩ head arguments) rest
    | .symbol "." => do
      let field := s.pop
      let .name name := field.peek.kind | return ← expect "an attribute name" field
      let selector ← match Lists.Attribute.resolve name with
        | some selector => pure selector
        | none =>
          if s.allowUnboundFields then pure (.unbound name)
          else failAt (.unsupported .attribute) s
      let rest := field.pop
      let rest := if s.allowFieldStores then
        { rest with lastField := some (s.peek.span, ⟨field.peek.span, name⟩) } else rest
      parsePostfix exprFuel fuel true (.scalarOp ⟨head.span.start, rest.lastEnd⟩ (.select selector) [head]) rest
    | .symbol "[" => do
      let bound := parseSliceBound (parseModuleOperand exprFuel fuel 0)
      let (start, tail) ← bound s.pop
      if tail.peek.kind = .symbol "]" then
        let some subscript := start | return ← expect "an expression" tail
        let rest := tail.pop
        return ← parsePostfix exprFuel fuel true (.index ⟨head.span.start, rest.lastEnd⟩ head subscript) rest
      let (stop, tail) ← bound (← consumeSymbol ":" tail)
      let (stride, close) ← if tail.peek.kind = .symbol ":" then bound tail.pop else pure (none, tail)
      let rest ← consumeSymbol "]" close
      parsePostfix exprFuel fuel true (.slice ⟨head.span.start, rest.lastEnd⟩ head start stop stride) rest
    | _ => return (head, s)
termination_by structural fuel _ _ _ => fuel

private def parseModuleOperand (exprFuel : Nat) :
    Nat → Nat → Stream → Except Diagnostic (CallOperand × Stream)
  | 0, _, s => failAt .exhausted s
  | fuel + 1, minimum, s =>
    parseExprWith
      { moduleExpressionGrammar with
        atom := fun minimum head => do
          if let some literal := head.peek.stringOperand? <|> head.peek.bytesOperand? then
            return some (literal, head.pop)
          match head.peek.kind with
          | .keyword "lambda" =>
            if minimum != 0 then return none
            let (parameters, keywordOnly, kwargs, start) ← parseParameters exprFuel
              (some fun _ => parseModuleOperand exprFuel fuel 0) ":" exprFuel head.pop [] none
            let (body, rest) ← parseModuleOperand exprFuel fuel 0 start
            return some (.lambda ⟨head.peek.span.start, rest.lastEnd⟩ parameters keywordOnly kwargs body, rest)
          | .symbol "{" =>
            let entry (next : Stream) := do
              let (key, colon) ← parseModuleOperand exprFuel fuel 0 next
              let (value, rest) ← parseModuleOperand exprFuel fuel 0 (← consumeSymbol ":" colon)
              return ((key, value), rest)
            return some (← parseCollectionOperand entry (parseModuleOperand exprFuel fuel 1)
              (parseModuleOperand exprFuel fuel 5)
              .dict (fun (key, value) => .dict key value) "}" exprFuel head)
          | .symbol "[" =>
            return some (← parseCollectionOperand (parseModuleOperand exprFuel fuel 0)
              (parseModuleOperand exprFuel fuel 1) (parseModuleOperand exprFuel fuel 5) .list .list "]" exprFuel head)
          | _ => return none
        suffix := fun start head rest =>
          let canCall := match start.peek.kind, head with
            | .name _, .scalar _ | .symbol "(", .scalar _ => true
            | _, _ => callableSuffixHead head
          parsePostfix exprFuel fuel canCall head rest } exprFuel minimum s
termination_by structural fuel _ _ => fuel

private def parseSpread (exprFuel : Nat) :
    Nat → Bool → Stream → Except Diagnostic (LocatedSpread CallOperand × Stream)
  | 0, _, s => failAt .exhausted s
  | fuel + 1, mapping, s => do
    let next := s.pop
    let (operand, rest) ← parseModuleOperand exprFuel fuel 0 next
    match operand with
    | .dict _ entries =>
      unless mapping do return ← failAt (.unsupported .callArguments) next
      for (key, _) in entries do
        unless (match key with | .string .. => true | _ => false) do
          throw ⟨.unsupported .spreadKey, key.span⟩
    | .display _ (.mapping _) => unless mapping do return ← failAt (.unsupported .callArguments) next
    | .display _ (.sequence ..) | .list .. | .tuple .. =>
      if mapping then return ← failAt (.unsupported .callArguments) next
    | _ => pure ()
    if rest.peek.kind != .symbol "," && hasExprSuffix rest then
      return ← failAt (.unsupported .callArguments) rest
    return (⟨⟨s.peek.span.start, rest.lastEnd⟩, operand⟩, rest)
termination_by structural fuel _ _ => fuel

-- Preserve explicit names, including repetitions, for the normalized validator.
-- Reject order errors here because the grouped call AST cannot represent them.
private def parseCallItem (exprFuel : Nat) :
    Nat → Stream → LocatedCallArguments → Except Diagnostic (LocatedCallArguments × Stream)
  | 0, s, _ => failAt .exhausted s
  | fuel + 1, s, args => do
    match s.peek.kind, s.pop.peek.kind with
    | .symbol "**", _ =>
      if args.starStar.isSome then return ← failAt (.callOrder .repeatedStarStar) s
      let (spread, rest) ← parseSpread exprFuel fuel true s
      return ({ args with starStar := some spread }, rest)
    | .symbol "*", _ =>
      if args.starStar.isSome then return ← failAt (.callOrder .argumentAfterStarStar) s
      if args.star.isSome then return ← failAt (.callOrder .repeatedStar) s
      let (spread, rest) ← parseSpread exprFuel fuel false s
      return ({ args with star := some spread }, rest)
    | kind, next =>
      if args.starStar.isSome then return ← failAt (.callOrder .argumentAfterStarStar) s
      if args.star.isSome then return ← failAt (.callOrder .argumentAfterStar) s
      if let (.name name, .symbol "=") := (kind, next) then
        let (value, rest) ← parseModuleOperand exprFuel fuel 0 s.pop.pop
        return ({ args with named := ⟨s.peek.span, name, value⟩ :: args.named }, rest)
      if !args.named.isEmpty then return ← failAt (.callOrder .positionalAfterNamed) s
      let (value, rest) ← parseModuleOperand exprFuel fuel 0 s
      return ({ args with positional := value :: args.positional }, rest)
termination_by structural fuel _ _ => fuel

private def parseCallArguments (exprFuel : Nat) :
    Nat → Stream → LocatedCallArguments → Except Diagnostic (LocatedCallArguments × Stream)
  | 0, s, _ => failAt .exhausted s
  | fuel + 1, s, args => do
    if s.peek.kind = .symbol ")" then
      return ({ args with positional := args.positional.reverse, named := args.named.reverse }, s.pop)
    let (args, rest) ← parseCallItem exprFuel fuel s args
    match rest.peek.kind with
    | .symbol "," => parseCallArguments exprFuel fuel rest.pop args
    | .symbol ")" =>
      return ({ args with positional := args.positional.reverse, named := args.named.reverse }, rest.pop)
    | _ => expect "',' or ')'" rest
termination_by structural fuel _ _ => fuel

end

private def parseModuleExpr (exprFuel : Nat) (s : Stream) : Except Diagnostic (CallOperand × Stream) :=
  parseModuleOperand exprFuel (4 * exprFuel) 0 s

-- Keep the scalar default grammar and admit one direct call at its root.
private def parsePlainModuleDefault : DefaultParser := fun fuel s => do
  if s.allowQuotedDefaults then
    let next := s.pop
    if let some operand := s.peek.quotedDefault? next.peek then
      return (operand, next)
  match s.remaining with
  | ⟨.name _, _⟩ :: ⟨.symbol "(", _⟩ :: _ =>
    let (value, rest) ← parseModuleExpr fuel s
    let .call _ (.scalar ⟨_, .read _⟩) arguments := value | failAt (.unsupported .call) s.pop
    let scalar := fun | CallOperand.scalar _ => true | _ => false
    unless arguments.named.isEmpty && arguments.star.isNone && arguments.starStar.isNone &&
        arguments.positional.all scalar do
      return ← failAt (.unsupported .callArguments) s.pop
    return (value, rest)
  | _ =>
    let (value, rest) ← parseLocatedExpr fuel s
    return (.scalar value, rest)

-- Select recursive expression parsing only for a comprehension-bearing default.
-- In a parsed module expression, the reserved keyword 'for' occurs only in a
-- comprehension clause. Restrict the check to tokens consumed by this expression.
private def parseModuleDefault : DefaultParser := fun fuel s => do
  let ordinary := parsePlainModuleDefault fuel s
  if ordinary.toOption.any (fun (_, rest) =>
      rest.peek.kind == .symbol "," || rest.peek.kind == .symbol ")") then
    return ← ordinary
  if let .ok (value, rest) := parseModuleExpr fuel s then
    if s.allowListDefaults && s.peek.kind == .symbol "[" then
      if let .list .. := value then
        if rest.peek.kind == .symbol "," || rest.peek.kind == .symbol ")" then
          return (value, rest)
    let consumed := s.remaining.takeWhile (fun token => token.span.start.byte < rest.lastEnd.byte)
    if consumed.any (fun token => token.kind == .keyword "for") then
      return (value, rest)
  ordinary

private def startsModuleExpr : TokenKind → Bool
  | .name _ | .integer _ | .float _ | .plainString _ | .decodedString _ | .decodedBytes _ => true
  | .symbol token => ["(", "[", "{", "+", "-", "~"].contains token
  | .keyword token => token == "not" || token == "lambda"
  | _ => false

private def parseNonScalarModuleExpr (exprFuel : Nat) (s : Stream) (valueSite : Bool := false) :
    Except Diagnostic (Option (CallOperand × Stream)) := do
  unless startsModuleExpr s.peek.kind do return none
  let parse := parseModuleExpr exprFuel
  let (value, rest) ← if valueSite && s.allowBareTupleValues then
    parseAssignmentValue parse exprFuel s else parse s
  if let .scalar _ := value then return none
  if rest.peek.kind = .symbol "," then failAt (.unsupported .tuple) rest
  else if hasExprSuffix rest then failAt (.unsupported .call) rest
  else return some (value, rest)

private def parsePatternAssignment (fuel : Nat) (s : Stream) :
    Except Diagnostic (Option (TargetPattern × CallOperand × Stream)) := do
  -- Commit to a pattern only at the statement's assignment marker.
  if let .ok (target, marker) := parseTargetPattern fuel s then
    if marker.peek.kind = .symbol "=" then
      let (value, rest) ← parseAssignmentValue (parseModuleExpr fuel) fuel marker.pop
      return some (target, value, rest)
  return none

private def augmentedOp : TokenKind → Option AugmentedOp
  | .symbol token =>
    match token with
    | "+=" => some .add
    | "-=" => some .sub
    | "*=" => some .mul
    | "/=" => some .div
    | "//=" => some .floorDiv
    | "%=" => some .mod
    | "<<=" => some .shiftLeft
    | ">>=" => some .shiftRight
    | "&=" => some .bitAnd
    | "^=" => some .bitXor
    | "|=" => some .bitOr
    | _ => none
  | _ => none

private def assignmentTarget {α : Type}
    (indexed : Option AugmentedOp → CallOperand → CallOperand → CallOperand → α)
    (named : Option (AugmentedOp → String → CallOperand → α))
    (marker : TokenKind) : CallOperand → Option (CallOperand → α)
  | .index _ receiver subscript =>
    if marker = .symbol "=" then some (indexed none receiver subscript)
    else (augmentedOp marker).map fun op => indexed (some op) receiver subscript
  | .scalar ⟨_, .read name⟩ => do
    let emit ← named
    let op ← augmentedOp marker
    return emit op name
  | .group _ value => assignmentTarget indexed named marker value
  | _ => none

private def parseTargetAssignment {α : Type} (fuel : Nat) (s : Stream)
    (indexed : Option AugmentedOp → CallOperand → CallOperand → CallOperand → α)
    (mixed : CallOperand → CallOperand → α)
    (named : Option (AugmentedOp → String → CallOperand → α) := none)
    (field : Option (FieldStoreTarget → CallOperand → α) := none) :
    Except Diagnostic (Option (α × Stream)) := do
  let parse := parseModuleExpr fuel
  if let .ok (target, marker) := parseAssignmentValue parse fuel s then
    let ordinary :=
      if marker.peek.kind == .symbol "=" && assignmentPatternHasIndex false target == some true then
        some (mixed target)
      else assignmentTarget indexed named marker.peek.kind target
    let store := if marker.peek.kind == .symbol "=" then (do
      let emit ← field
      let (dot, name) ← marker.lastField
      let target ← FieldStoreTarget.ofSelector? dot name target
      return emit target) else none
    let emit := ordinary <|> store
    if let some emit := emit then
      let (value, rest) ← parseAssignmentValue parse fuel marker.pop
      return some (emit value, rest)
  return none

private def parseFunctionSmall (exprFuel : Nat) (inFunction : Bool) (s : Stream) :
    Except Diagnostic (FunctionStmt × Stream) := do
  if inFunction then
    match s.remaining with
    | ⟨.keyword "return", _⟩ :: _ =>
      if let some (value, rest) ← parseNonScalarModuleExpr exprFuel s.pop true then
        return (.returnCall value, rest)
    | ⟨.name target, _⟩ :: ⟨.symbol "=", _⟩ :: _ =>
      if let some (value, rest) ← parseNonScalarModuleExpr exprFuel s.pop.pop true then
        return (.assignCall target value, rest)
    | _ =>
      if let some (target, value, rest) ← parsePatternAssignment exprFuel s then
        return (.assignTarget target value, rest)
      if let some parsed ← parseTargetAssignment exprFuel s
          (fun op => op.elim FunctionStmt.setIndex FunctionStmt.augmentIndex)
          .assignMixedTarget (some .augmentName) (some .setField) then
        return parsed
      if let some (value, rest) ← parseNonScalarModuleExpr exprFuel s then
        return (.evalCall value, rest)
  let (stmt, rest) ← parseSmallStmt exprFuel inFunction s
  return (.scalar stmt, rest)

private def moduleSuite : SuiteGrammar FunctionStmt CallOperand where
  small := parseFunctionSmall
  test := parseModuleExpr
  branch := .branch
  iterable := parseModuleExpr
  loopTarget := fun fuel => parseForTarget (parseModuleOperand fuel (4 * fuel) 5) fuel
  forIn := some (Sum.elim FunctionStmt.forIn FunctionStmt.forInMixed)
  breakLoop := some .breakLoop
  continueLoop := some .continueLoop
  define := some .define
  defaultValue := some parseModuleDefault
  inlineSuite := true

private def parseFileSmall (exprFuel : Nat) (s : Stream) : Except Diagnostic (FileCommand × Stream) := do
  match s.remaining with
  | ⟨.name target, _⟩ :: ⟨.symbol "=", _⟩ :: _ =>
    let rhs := s.pop.pop
    if let some (value, rest) ← parseNonScalarModuleExpr exprFuel rhs true then
      return (.assignCall target value, rest)
    let (stmt, rest) ← parseSmallStmt exprFuel false s
    return (.simple stmt, rest)
  | _ =>
    if let some (target, value, rest) ← parsePatternAssignment exprFuel s then
      return (.assignTarget target value, rest)
    if let some parsed ← parseTargetAssignment exprFuel s
        (fun op => op.elim FileCommand.setIndex FileCommand.augmentIndex)
        .assignMixedTarget none (some .setField) then
      return parsed
    if let some (value, rest) ← parseNonScalarModuleExpr exprFuel s then
      return (.evalCall value, rest)
    let (stmt, rest) ← parseSmallStmt exprFuel false s
    return (.simple stmt, rest)

private def parseLoadString (description : String) (s : Stream) :
    Except Diagnostic (LocatedString × Stream) :=
  match s.peek.kind with
  | .plainString value => .ok (⟨s.peek.span, value⟩, s.pop)
  | .decodedString _ | .decodedBytes _ | .outside .quotedLiteral => failAt (.unsupported .quotedLiteral) s
  | _ => expect description s

private def parseLoadExport (profile : IdentifierProfile) (s : Stream) :
    Except Diagnostic (LocatedString × Stream) := do
  let (name, rest) ← parseLoadString "a quoted export name" s
  if name.text.toList.any (fun c => c.toNat ≥ 128) then
    return ← failAt (.unsupported .nonAsciiName) s
  unless isAsciiIdentifierWith profile name.text do return ← failAt (.invalidImportName name.text) s
  return (name, rest)

private def parseLoadImport (profile : IdentifierProfile) (s : Stream) :
    Except Diagnostic (LocatedImport × Stream) := do
  match s.peek.kind with
  | .name alias =>
    let (name, rest) ← parseLoadExport profile (← consumeSymbol "=" s.pop)
    return (⟨name, ⟨s.peek.span, alias⟩⟩, rest)
  | .outside .nonAsciiName => failAt (.unsupported .nonAsciiName) s
  | _ =>
    let (name, rest) ← parseLoadExport profile s
    return (⟨name, name⟩, rest)

private def parseLoad (profile : IdentifierProfile) (fuel : Nat) (s : Stream) :
    Except Diagnostic (FileCommand × Stream) := do
  let (label, rest) ← parseLoadString "a quoted module label" (← consumeSymbol "(" s.pop)
  if rest.peek.kind = .symbol ")" then return ← expect "an imported name" rest
  let next ← consumeSymbol "," rest
  if next.peek.kind = .symbol ")" then return ← expect "an imported name" next
  let (imports, rest) ← parseDisplayItems (parseLoadImport profile) ")" fuel next []
  return (.load label imports, rest)

private def parseFileCommands (profile : IdentifierProfile) (exprFuel : Nat) :
    Nat → Bool → Bool → Stream → List LocatedFileCommand → Except Diagnostic (List LocatedFileCommand)
  | 0, _, _, s, _ => failAt .exhausted s
  | fuel + 1, lineStart, leading, s, commands => do
    match s.peek.kind with
    | .eof => return commands.reverse
    | .newline => parseFileCommands profile exprFuel fuel true leading s.pop commands
    | .keyword "def" =>
      unless lineStart do return ← expect "a simple statement" s
      let (fn, rest) ← parseFunctionAt moduleSuite exprFuel (exprFuel + 1) s
      parseFileCommands profile exprFuel fuel true false rest (⟨fn.span, .define fn⟩ :: commands)
    | .keyword "if" | .keyword "for" =>
      unless lineStart do return ← expect "a simple statement" s
      if s.peek.kind = .keyword "if" then failAt .topLevelIf s
      else failAt (.unsupported .compoundStatement) s
    | _ =>
      let isLoad := s.peek.kind == .keyword "load"
      let small := if isLoad then do
          unless leading do return ← failAt (.unsupported .lateLoad) s
          parseLoad profile exprFuel s
        else parseFileSmall exprFuel s
      let (command, rest) ← small
      let located := ⟨⟨s.peek.span.start, rest.lastEnd⟩, command⟩
      let (lineStart, next) ← finishSmallStmt rest
      parseFileCommands profile exprFuel fuel lineStart isLoad next (located :: commands)

private def parseFileTokens (profile : IdentifierProfile) (tokens : List Token) :
    Except Diagnostic (List LocatedFileCommand) :=
  let fuel := parserFuel tokens
  parseFileCommands profile fuel fuel true true { remaining := tokens } []

/-- Parse a file with leading loads, function definitions, and postfix call statements. -/
def parseFileWith (profile : IdentifierProfile) (source : String) : Except Diagnostic (List LocatedFileCommand) := do
  parseFileTokens profile (← lexWith profile source)

def parseFile (source : String) : Except Diagnostic (List LocatedFileCommand) := parseFileWith .legacy source

/-- Parse a file directly from UTF-8 bytes, preserving original source spans. -/
def parseFileUtf8With (profile : IdentifierProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  parseFileTokens profile (← lexUtf8With profile source)

@[expose] def parseFileUtf8 (source : ByteArray) : Except Diagnostic (List LocatedFileCommand) :=
  parseFileUtf8With .legacy source

private def parseFileFieldTokens (profile : IdentifierProfile) (tokens : List Token) :
    Except Diagnostic (List LocatedFileCommand) :=
  match parseFileTokens profile tokens with
  | .error ⟨.unsupported .attribute, _⟩ =>
    let fuel := parserFuel tokens
    parseFileCommands profile fuel fuel true true { remaining := tokens, allowUnboundFields := true } []
  | acceptedOrOtherError => acceptedOrOtherError

/-- Admit unbound field names in the existing module postfix grammar. On a
stock attribute refusal only, retry on the same spanned tokens. Neither pass
resolves names or executes source. -/
def parseFileUtf8WithFields (profile : IdentifierProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  parseFileFieldTokens profile (← lexUtf8With profile source)

/-- Independent source-intake options for complete module files. No option
provisions modules, host bindings, or a runtime carrier. -/
structure FileProfile where
  identifiers : IdentifierProfile := .legacy
  indentation : IndentationProfile := .spaceOnly
  unboundFields : Bool := false
  deriving DecidableEq, Repr

private def parseProfileTokens (profile : FileProfile) (tokens : List Token) :
    Except Diagnostic (List LocatedFileCommand) :=
  if profile.unboundFields then parseFileFieldTokens profile.identifiers tokens
  else parseFileTokens profile.identifiers tokens

/-- Parse original bytes with the selected lexical and postfix policies. -/
def parseFileUtf8WithProfile (profile : FileProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  parseProfileTokens profile (← lexUtf8WithIndentation profile.identifiers profile.indentation source)

/-- Admit plain `receiver.field = rhs` at the raw AST boundary only.
Previously accepted files keep their original trees and spans. The retry
uses the same tokens and identifier/postfix policy; it does not enable
field-store execution, augmented or destructuring field targets. -/
def parseFileUtf8WithFieldStores (profile : FileProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  let tokens ← lexUtf8WithIndentation profile.identifiers profile.indentation source
  match parseProfileTokens profile tokens with
  | .ok commands => return commands
  | .error _ =>
    let fuel := parserFuel tokens
    parseFileCommands profile.identifiers fuel fuel true true
      { remaining := tokens, allowUnboundFields := profile.unboundFields, allowFieldStores := true } []

/-- The opt-in leaves every previously accepted located command unchanged. -/
theorem parseFileUtf8WithFieldStores_retains {profile : FileProfile} {source : ByteArray}
    {commands : List LocatedFileCommand} (accepted : parseFileUtf8WithProfile profile source = .ok commands) :
    parseFileUtf8WithFieldStores profile source = .ok commands := by
  cases scan : lexUtf8WithIndentation profile.identifiers profile.indentation source <;>
    simp_all [parseFileUtf8WithProfile, parseFileUtf8WithFieldStores, bind, Except.bind, pure, Except.pure]

private def parseQuotedDefaultTokens (profile : FileProfile) (tokens : List Token) :
    Except Diagnostic (List LocatedFileCommand) :=
  match parseProfileTokens profile tokens with
  | .error ⟨.unsupported .quotedLiteral, _⟩ =>
    let fuel := parserFuel tokens
    parseFileCommands profile.identifiers fuel fuel true true
      { remaining := tokens, allowUnboundFields := profile.unboundFields, allowQuotedDefaults := true } []
  | other => other

/-- Opt into whole, directly quoted text or bytes defaults in named definitions.
Retry only a quoted-literal refusal and use the same spanned tokens. -/
def parseFileUtf8WithQuotedDefaults (profile : FileProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  parseQuotedDefaultTokens profile (← lexUtf8WithIndentation profile.identifiers profile.indentation source)

/-- Quoted-default admission does not change any previously accepted commands or spans. -/
theorem parseFileUtf8WithQuotedDefaults_retains {profile : FileProfile} {source : ByteArray}
    {commands : List LocatedFileCommand} (accepted : parseFileUtf8WithProfile profile source = .ok commands) :
    parseFileUtf8WithQuotedDefaults profile source = .ok commands := by
  cases scanned : lexUtf8WithIndentation profile.identifiers profile.indentation source <;>
    simp_all [parseFileUtf8WithProfile, parseFileUtf8WithQuotedDefaults, parseQuotedDefaultTokens, bind, Except.bind]

private def parseListDefaultTokens (profile : FileProfile) (tokens : List Token) :
    Except Diagnostic (List LocatedFileCommand) :=
  match parseQuotedDefaultTokens profile tokens with
  | .error ⟨.unsupported .collection, _⟩ =>
    let fuel := parserFuel tokens
    parseFileCommands profile.identifiers fuel fuel true true
      { remaining := tokens, allowUnboundFields := profile.unboundFields,
        allowQuotedDefaults := true, allowListDefaults := true } []
  | other => other

/-- In addition to quoted defaults, admit a whole list display as a default
in a named definition. Only a collection refusal triggers another parse of
these same tokens; parsing does not evaluate the display. -/
def parseFileUtf8WithListDefaults (profile : FileProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  parseListDefaultTokens profile (← lexUtf8WithIndentation profile.identifiers profile.indentation source)

/-- The additional intake path preserves every previously accepted token tree
and its spans, including those requiring the quoted-default opt-in. -/
theorem parseFileUtf8WithListDefaults_retains {profile : FileProfile} {source : ByteArray}
    {commands : List LocatedFileCommand}
    (accepted : parseFileUtf8WithQuotedDefaults profile source = .ok commands) :
    parseFileUtf8WithListDefaults profile source = .ok commands := by
  cases scanned : lexUtf8WithIndentation profile.identifiers profile.indentation source <;>
    simp_all [parseFileUtf8WithListDefaults, parseListDefaultTokens, parseFileUtf8WithQuotedDefaults, bind, Except.bind]

/-- Allow an unparenthesized tuple on the right of a simple name assignment
or as a return value. Only a tuple refusal retries the same spanned tokens.
Commas in call arguments, lambda bodies and defaults keep their grammar. -/
def parseFileUtf8WithBareTupleValues (profile : FileProfile) (source : ByteArray) :
    Except Diagnostic (List LocatedFileCommand) := do
  let tokens ← lexUtf8WithIndentation profile.identifiers profile.indentation source
  match parseListDefaultTokens profile tokens with
  | .error ⟨.unsupported .tuple, _⟩ =>
    let fuel := parserFuel tokens
    parseFileCommands profile.identifiers fuel fuel true true
      { remaining := tokens, allowUnboundFields := profile.unboundFields,
        allowQuotedDefaults := true, allowListDefaults := true, allowBareTupleValues := true } []
  | other => other

/-- No previously accepted token tree or location is changed. -/
theorem parseFileUtf8WithBareTupleValues_retains {profile : FileProfile} {source : ByteArray}
    {commands : List LocatedFileCommand}
    (accepted : parseFileUtf8WithListDefaults profile source = .ok commands) :
    parseFileUtf8WithBareTupleValues profile source = .ok commands := by
  cases scanned : lexUtf8WithIndentation profile.identifiers profile.indentation source <;>
    simp_all [parseFileUtf8WithListDefaults, parseFileUtf8WithBareTupleValues, bind, Except.bind]

end Silmaril.Languages.Starlark.Frontend
