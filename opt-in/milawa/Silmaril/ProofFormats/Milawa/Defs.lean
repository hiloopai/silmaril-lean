module

public import Silmaril.Logic.Milawa.Staged.Defs
public import Silmaril.Formats.SExp.CommonLisp.Defs
public import Std.Data.HashMap.Basic

/-!
# Milawa inline event reader

The Common Lisp lexer and generic dotted-list grammar read the wire syntax. Numeric labels
are separate tokens. Their scope is the outer event list and only already read objects may
be referenced. Lowering checks the exact term, formula, appeal and event shapes.
-/

public section

namespace Silmaril.Milawa.Wire

open Silmaril.Formats
open Silmaril.Formats.SExpReader (Lexer Token Step)
open Silmaril.Formats.SExpLexical (takeToken)

inductive Atom where
  | ordinary (atom : CommonLisp.Atom)
  | label (id : Nat)
  | reference (id : Nat)

private def ordinaryToken : Token CommonLisp.Atom Unit → Token Atom Unit
  | .atom a => .atom (.ordinary a)
  | .open head c dotted => .open (head.map .ordinary) c dotted
  | .close c => .close c
  | .dot => .dot
  | .prefix a => .prefix (.ordinary a)

private def labelToken (input : List Char) : Step Atom Unit (List Char) :=
  let (digits, suffix) := takeToken Char.isDigit input
  match (String.ofList digits).toNat?, suffix with
  | some id, '=' :: rest => .token (.prefix (.label id)) rest
  | some id, '#' :: rest => .token (.atom (.reference id)) rest
  | _, _ => .error

private def adjacentLetters : List Char → Bool
  | a :: b :: rest => (a.isAlpha && b.isAlpha) || adjacentLetters (b :: rest)
  | _ => false

private def step (input : List Char) : Step Atom Unit (List Char) :=
  match CommonLisp.skip input with
  | none => .error
  | some [] => .eof
  | some ('#' :: rest) => labelToken rest
  | some (c :: rest) =>
    match CommonLisp.dispatch c rest with
    | .token t tail => .token (ordinaryToken t) tail
    | .error =>
      -- The common lexer rejects a superset of potential numbers. Adjacent letters
      -- rule out that classification for source names such as 1CDR.
      let (token, tail) := takeToken (fun ch => !CommonLisp.terminates ch) (c :: rest)
      if token.all CommonLisp.potChar && token.any Char.isDigit && adjacentLetters token then
        .token (.atom (.ordinary (.symbol (String.ofList (token.map Char.toUpper))))) tail
      else .error
    | .eof => .eof

private structure Input where
  remaining : List Char
  budget : Nat

private def inputFromString (text : String) : Input :=
  ⟨text.toList, text.length⟩

-- A decimal label or any other token consumes at least one character. A token budget seeded
-- by the input length avoids rescanning the whole remaining stream on every lexer step.
private def lexer : Lexer Atom Unit Input := ⟨fun input =>
  match step input.remaining with
  | .token token tail => .token token ⟨tail, input.budget - 1⟩
  | .error => .error
  | .eof => .eof, Input.budget⟩

private abbrev Labels := Std.HashMap Nat Object

private def resolveAtom (allowRuntimeName : Bool) : CommonLisp.Atom → Except String Object
  | .symbol name => pure (.symbol name)
  | .qualified "CL-USER" "FUNCALL" true =>
    if allowRuntimeName then pure (.symbol "CL-USER::FUNCALL")
    else throw "unsupported Milawa object or reader form"
  | .rational q =>
    if q.isInt && q.num >= 0 then pure (.nat q.num.toNat)
    else throw "expected a natural number"
  | _ => throw "unsupported Milawa object or reader form"

private def resolve (allowRuntimeName : Bool) (labels : Labels) : SExp2 Atom → Except String (Object × Labels)
  | .nil => pure (.nil, labels)
  | .atom (.ordinary atom) => return (← resolveAtom allowRuntimeName atom, labels)
  | .atom (.reference id) => do
    let some object := labels[id]? | throw s!"undefined numeric label {id}"
    pure (object, labels)
  | .cons (.atom (.label id)) (.cons body .nil) => do
    if (labels[id]?).isSome then throw s!"duplicate numeric label {id}"
    let (object, labels') ← resolve allowRuntimeName labels body
    if (labels'[id]?).isSome then throw s!"duplicate numeric label {id}"
    pure (object, labels'.insert id object)
  | .cons left right => do
    let (car, labels') ← resolve allowRuntimeName labels left
    let (cdr, labels'') ← resolve allowRuntimeName labels' right
    pure (.cons car cdr, labels'')
  | .atom _ => throw "unsupported Milawa object or reader form"

/-- Read one complete object, with a fresh sharing-label context. -/
def readObject (text : String) : Except String Object := do
  let some raw := SExpReader.read lexer (inputFromString text) | throw "invalid Milawa object syntax"
  return (← resolve false {} raw).1

/-- A value and, for a cons, the exact indices of its two components. -/
structure ProofObjectNode where
  value : Object
  children : Option (Nat × Nat) := none

structure ProofObjectGraph where
  nodes : Array ProofObjectNode
  root : Nat

private structure GraphReader where
  nodes : Array ProofObjectNode := #[]
  labels : Std.HashMap Nat Nat := {}

private def GraphReader.push (reader : GraphReader) (node : ProofObjectNode) : Nat × GraphReader :=
  (reader.nodes.size, { reader with nodes := reader.nodes.push node })

private def resolveProofGraph (reader : GraphReader) :
    SExp2 Atom → Except String (Nat × GraphReader)
  | .nil => pure (reader.push ⟨.nil, none⟩)
  | .atom (.ordinary atom) => return reader.push ⟨← resolveAtom false atom, none⟩
  | .atom (.reference id) => do
    let some index := reader.labels[id]? | throw s!"undefined numeric label {id}"
    pure (index, reader)
  | .cons (.atom (.label id)) (.cons body .nil) => do
    if reader.labels.contains id then throw s!"duplicate numeric label {id}"
    let (index, after) ← resolveProofGraph reader body
    if after.labels.contains id then throw s!"duplicate numeric label {id}"
    return (index, { after with labels := after.labels.insert id index })
  | .cons left right => do
    let (car, afterLeft) ← resolveProofGraph reader left
    let (cdr, afterRight) ← resolveProofGraph afterLeft right
    let some x := afterRight.nodes[car]? | throw "invalid car index"
    let some y := afterRight.nodes[cdr]? | throw "invalid cdr index"
    return afterRight.push ⟨.cons x.value y.value, some (car, cdr)⟩
  | .atom _ => throw "unsupported Milawa object or reader form"

/-- Read with a fresh label scope, retaining the explicit sharing in the file. -/
def readProofObjectGraph (text : String) : Except String ProofObjectGraph := do
  let some raw := SExpReader.read lexer (inputFromString text) | throw "invalid Milawa object syntax"
  let (root, reader) ← resolveProofGraph {} raw
  return ⟨reader.nodes, root⟩

/-- Read the leading datum with a fresh label context. Subsequent source text is ignored. -/
def readLeadingObject (text : String) (allowRuntimeName : Bool := false) : Except String Object := do
  let some (raw, _) := SExpReader.readPrefix lexer (inputFromString text) | throw "invalid leading Milawa datum"
  return (← resolve allowRuntimeName {} raw).1

/-- Inline streams share numeric labels across events. -/
structure InlineCursor where
  remaining : List Char
  budget : Nat
  labels : Std.HashMap Nat Object

def openInline (text : String) : Except String InlineCursor :=
  match lexer.next (inputFromString text) with
  | .token (.open none () true) input => pure ⟨input.remaining, input.budget, {}⟩
  | _ => throw "expected the outer event list"

def InlineCursor.next (cursor : InlineCursor) : Except String (Object × InlineCursor) := do
  let some (raw, tail) := SExpReader.readPrefix lexer ⟨cursor.remaining, cursor.budget⟩
    | throw "invalid or missing event syntax"
  let (event, labels) ← resolve false cursor.labels raw
  return (event, ⟨tail.remaining, tail.budget, labels⟩)

def InlineCursor.atEnd (cursor : InlineCursor) : Bool :=
  match lexer.next ⟨cursor.remaining, cursor.budget⟩ with
  | .token (.close ()) tail =>
    match lexer.next tail with
    | .eof => true
    | _ => false
  | _ => false

private def splitProofPath : SExp2 Atom → Except String (SExp2 Atom × String)
  | .cons (.atom (.ordinary (.string path))) .nil => pure (.nil, path)
  | .cons head rest => do
    let (rest, path) ← splitProofPath rest
    return (.cons head rest, path)
  | _ => throw "expected a final standalone proof path"

/-- A standalone command's only string is its proof path. Proof files are read separately
with their own numeric label scopes. -/
def readStandaloneCommand (text : String) : Except String (Object × Option String) := do
  let some raw := SExpReader.read lexer (inputFromString text)
    | throw "invalid standalone command syntax"
  match raw with
  | .cons (.atom (.ordinary (.symbol tag))) _ =>
    if tag = "VERIFY" || tag = "DEFINE" then
      let (header, path) ← splitProofPath raw
      return ((← resolve false {} header).1, some path)
    else
      return ((← resolve false {} raw).1, none)
  | _ => throw "invalid standalone command"

/-- Decode a proper alist of dotted symbol and natural-number entries. -/
def decodeArities : Object → Except String ArityTable
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol name) (.nat arity)) tail =>
    return (name, arity) :: (← decodeArities tail)
  | _ => throw "invalid arity table"

private def decodeFormals : Object → Except String (List String)
  | .symbol "NIL" => pure []
  | .cons (.symbol name) rest => return name :: (← decodeFormals rest)
  | _ => throw "invalid lambda formal list"

mutual
  def decodeTerm : Object → Except String Term
    | .symbol x =>
      if variableName x then pure (.var x) else throw "expected a variable"
    | .cons (.symbol "QUOTE") (.cons value (.symbol "NIL")) => pure (.quote value)
    | .cons (.symbol f) args => do
      if !functionName f then throw s!"invalid function name {f}"
      return .call f (← decodeArgs args)
    | .cons (.cons (.symbol "LAMBDA") (.cons rawFormals (.cons rawBody (.symbol "NIL")))) rawActuals => do
      let formals ← decodeFormals rawFormals
      let body ← decodeTerm rawBody
      let actuals ← decodeArgs rawActuals
      if lambdaBinderValid formals body actuals then
        return .lambdaApp formals body actuals
      else throw "invalid lambda formals, scope or argument count"
    | _ => throw "invalid term"

  def decodeArgs : Object → Except String Arguments
    | .symbol "NIL" => pure .nil
    | .cons head tail => return .cons (← decodeTerm head) (← decodeArgs tail)
    | _ => throw "improper term argument list"
end

def decodeFormula : Object → Except String Formula
  | .cons (.symbol "PEQUAL*") (.cons a (.cons b (.symbol "NIL"))) =>
    return .pequal (← decodeTerm a) (← decodeTerm b)
  | .cons (.symbol "PNOT*") (.cons a (.symbol "NIL")) => return .pnot (← decodeFormula a)
  | .cons (.symbol "POR*") (.cons a (.cons b (.symbol "NIL"))) =>
    return .por (← decodeFormula a) (← decodeFormula b)
  | _ => throw "invalid formula"

def decodeFormulas : Object → Except String (List Formula)
  | .symbol "NIL" => pure []
  | .cons head tail => return (← decodeFormula head) :: (← decodeFormulas tail)
  | _ => throw "invalid formula list"

private def decodeMethod (extension : String → Except String Method) : String → Except String Method
  | "AXIOM" => pure .axiom
  | "THEOREM" => pure .theorem
  | "PROPOSITIONAL-SCHEMA" => pure .propositionalSchema
  | "EXPANSION" => pure .expansion
  | "CONTRACTION" => pure .contraction
  | "ASSOCIATIVITY" => pure .associativity
  | "CUT" => pure .cut
  | "INSTANTIATION" => pure .instantiation
  | "FUNCTIONAL-EQUALITY" => pure .functionalEquality
  | "BASE-EVAL" => pure .baseEval
  | "BETA-REDUCTION" => pure .betaReduction
  | name => extension name

private def unsupportedMethod (name : String) : Except String Method :=
  throw s!"unsupported appeal method {name}"

private def stagedMethod : String → Except String Method
  | "BUILD.COMMUTE-OR" => pure .commuteOr
  | name => unsupportedMethod name

private def decodeSigma : Object → Except String Substitution
  | .symbol "NIL" => pure []
  | .cons (.cons (.symbol key) replacement) rest => do
    if !variableName key then throw "invalid substitution key"
    return (key, ← decodeTerm replacement) :: (← decodeSigma rest)
  | _ => throw "invalid substitution list"

private def decodeSigmas : Object → Except String (List Substitution)
  | .symbol "NIL" => pure []
  | .cons head tail => return (← decodeSigma head) :: (← decodeSigmas tail)
  | _ => throw "invalid list of substitutions"

private def decodeBranches : List Formula → Object → Except String (List InductionBranch)
  | [], .symbol "NIL" => pure []
  | condition :: rest, .cons head tail =>
    return ⟨condition, ← decodeSigmas head⟩ :: (← decodeBranches rest tail)
  | _, _ => throw "induction cases and substitution lists must have equal lengths"

private def decodeInduction : Object → Except String InductionData
  | .cons measure (.cons cases (.cons substitutions (.symbol "NIL"))) =>
    return ⟨← decodeTerm measure, ← decodeBranches (← decodeFormulas cases) substitutions⟩
  | _ => throw "invalid induction extras"

private def decodeExtras (method : Method) (raw : Object) : Except String (Option Substitution) :=
  match method, raw with
  | _, .symbol "NIL" => pure none
  | .instantiation, raw => some <$> decodeSigma raw
  | _, _ => throw "unexpected appeal extras"

/-- Decode an appeal method and its exact extras for either representation. -/
def decodeAppealHead (extension : String → Except String Method) (tag : String)
    (rawExtras : Object) : Except String (Method × Option Substitution) := do
  if tag == "INDUCTION" then
    return (.induction (← decodeInduction rawExtras), none)
  else
    let method ← decodeMethod extension tag
    return (method, ← decodeExtras method rawExtras)

mutual
  def decodeAppealWith (extension : String → Except String Method) : Object → Except String Appeal
    | .cons (.symbol tag) (.cons result rest) => do
      let conclusion ← decodeFormula result
      let (subproofs, rawExtras) ← decodeAppealTail extension rest
      let (method, extras) ← decodeAppealHead extension tag rawExtras
      return .node method conclusion subproofs extras
    | _ => throw "invalid appeal"

  private def decodeAppealTail (extension : String → Except String Method) : Object → Except String (List Appeal × Object)
    | .symbol "NIL" => pure ([], .nil)
    | .cons subproofs (.symbol "NIL") => return (← decodeAppealListWith extension subproofs, .nil)
    | .cons subproofs (.cons extras (.symbol "NIL")) => return (← decodeAppealListWith extension subproofs, extras)
    | _ => throw "invalid appeal subproof and extras fields"

  def decodeAppealListWith (extension : String → Except String Method) :
      Object → Except String (List Appeal)
    | .symbol "NIL" => pure []
    | .cons first rest => return (← decodeAppealWith extension first) :: (← decodeAppealListWith extension rest)
    | _ => throw "improper subproof list"
end

def decodeAppeal : Object → Except String Appeal := decodeAppealWith unsupportedMethod

def decodeAppealList : Object → Except String (List Appeal) :=
  decodeAppealListWith unsupportedMethod

def decodeEvent : Object → Except String VerifyEvent
  | .cons (.symbol "VERIFY") (.cons (.symbol name) (.cons statement (.cons appeal (.symbol "NIL")))) =>
    return ⟨name, ← decodeFormula statement, ← decodeAppeal appeal⟩
  | .cons (.symbol "VERIFY") _ => throw "invalid VERIFY event"
  | .cons (.symbol tag) _ => throw s!"unsupported event {tag}"
  | _ => throw "invalid event"

private def prefixEvents {α : Type} (decode : Object → Except String α) (cursor : InlineCursor) :
    Nat → Except String (List α)
  | 0 => pure []
  | count + 1 => do
    let (raw, next) ← cursor.next
    return (← decode raw) :: (← prefixEvents decode next count)

private def readPrefixWith {α : Type} (decode : Object → Except String α)
    (count : Nat) (text : String) : Except String (List α) := do
  prefixEvents decode (← openInline text) count

/-- Read the requested prefix of an inline event list. The suffix is left outside the profile. -/
def readPrefix : Nat → String → Except String (List VerifyEvent) := readPrefixWith decodeEvent

private def stagedAppeal (extension : String → Except String Method) (raw : Object) : Option Appeal := do
  let proof ← (decodeAppealWith extension raw).toOption
  if (decodeFormula raw.cdr.car).toOption = some proof.conclusion then some proof else none

/-- Use the original second field as the conclusion of every supported appeal. -/
def stagedSyntaxWith (extension : String → Except String Method) : Staged.Syntax where
  formula raw := (decodeFormula raw).toOption
  appeal := stagedAppeal extension
  arities raw := (decodeArities raw).toOption
  conclusion := by
    intro raw proof h
    cases decode : (decodeAppealWith extension raw).toOption <;> simp [stagedAppeal, decode] at h
    exact h.2 ▸ h.1

def stagedSyntax : Staged.Syntax := stagedSyntaxWith stagedMethod

/-- Decode inline VERIFY and exact two-element SWITCH commands. File references and
declaration events are outside this frozen profile. -/
def decodeStagedEvent : Object → Except String Staged.Event
  | .cons (.symbol "VERIFY") (.cons (.symbol name) (.cons statement (.cons appeal (.symbol "NIL")))) =>
    pure (.verify name statement appeal)
  | .cons (.symbol "SWITCH") (.cons (.symbol name) (.symbol "NIL")) => pure (.switch name)
  | .cons (.symbol "VERIFY") _ => throw "invalid VERIFY event"
  | .cons (.symbol "SWITCH") _ => throw "invalid SWITCH event"
  | .cons (.symbol tag) _ => throw s!"unsupported event {tag}"
  | _ => throw "invalid event"

def readStagedPrefix : Nat → String → Except String (List Staged.Event) :=
  readPrefixWith decodeStagedEvent

end Silmaril.Milawa.Wire
