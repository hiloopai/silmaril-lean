module

public import Silmaril.Logic.Milawa.Defs
public import Silmaril.Formats.SExp.CommonLisp.Defs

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

private def step (input : List Char) : Step Atom Unit (List Char) :=
  match CommonLisp.skip input with
  | none => .error
  | some [] => .eof
  | some ('#' :: rest) => labelToken rest
  | some (c :: rest) =>
    match CommonLisp.dispatch c rest with
    | .token t tail => .token (ordinaryToken t) tail
    | .error => .error
    | .eof => .eof

private def lexer : Lexer Atom Unit (List Char) := ⟨step, List.length⟩

private abbrev Labels := List (Nat × Object)

private def resolve (labels : Labels) : SExp2 Atom → Except String (Object × Labels)
  | .nil => pure (.nil, labels)
  | .atom (.ordinary (.symbol name)) => pure (.symbol name, labels)
  | .atom (.ordinary (.rational q)) =>
    if q.isInt && q.num >= 0 then pure (.nat q.num.toNat, labels)
    else throw "expected a natural number"
  | .atom (.reference id) => do
    let some object := labels.lookup id | throw s!"undefined numeric label {id}"
    pure (object, labels)
  | .cons (.atom (.label id)) (.cons body .nil) => do
    if (labels.lookup id).isSome then throw s!"duplicate numeric label {id}"
    let (object, labels') ← resolve labels body
    if (labels'.lookup id).isSome then throw s!"duplicate numeric label {id}"
    pure (object, (id, object) :: labels')
  | .cons left right => do
    let (car, labels') ← resolve labels left
    let (cdr, labels'') ← resolve labels' right
    pure (.cons car cdr, labels'')
  | .atom _ => throw "unsupported Milawa object or reader form"

/-- Read one complete object, with a fresh sharing-label context. -/
def readObject (text : String) : Except String Object := do
  let some raw := SExpReader.read lexer text.toList | throw "invalid Milawa object syntax"
  return (← resolve [] raw).1

/-- Read the leading datum with a fresh label context. Subsequent source text is ignored. -/
def readLeadingObject (text : String) : Except String Object := do
  let some (raw, _) := SExpReader.readPrefix lexer text.toList | throw "invalid leading Milawa datum"
  return (← resolve [] raw).1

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

private def decodeMethod : String → Except String Method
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
  | name => throw s!"unsupported appeal method {name}"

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

mutual
  def decodeAppeal : Object → Except String Appeal
    | .cons (.symbol tag) (.cons result rest) => do
      let conclusion ← decodeFormula result
      let (subproofs, rawExtras) ← decodeAppealTail rest
      if tag == "INDUCTION" then
        return .node (.induction (← decodeInduction rawExtras)) conclusion subproofs none
      else
        let method ← decodeMethod tag
        return .node method conclusion subproofs (← decodeExtras method rawExtras)
    | _ => throw "invalid appeal"

  private def decodeAppealTail : Object → Except String (List Appeal × Object)
    | .symbol "NIL" => pure ([], .nil)
    | .cons subproofs (.symbol "NIL") => return (← decodeAppealList subproofs, .nil)
    | .cons subproofs (.cons extras (.symbol "NIL")) => return (← decodeAppealList subproofs, extras)
    | _ => throw "invalid appeal subproof and extras fields"

  private def decodeAppealList : Object → Except String (List Appeal)
    | .symbol "NIL" => pure []
    | .cons first rest => return (← decodeAppeal first) :: (← decodeAppealList rest)
    | _ => throw "improper subproof list"
end

def decodeEvent : Object → Except String VerifyEvent
  | .cons (.symbol "VERIFY") (.cons (.symbol name) (.cons statement (.cons appeal (.symbol "NIL")))) =>
    return ⟨name, ← decodeFormula statement, ← decodeAppeal appeal⟩
  | .cons (.symbol "VERIFY") _ => throw "invalid VERIFY event"
  | .cons (.symbol tag) _ => throw s!"unsupported event {tag}"
  | _ => throw "invalid event"

private def prefixEvents (labels : Labels) (input : List Char) : Nat → Except String (List VerifyEvent)
  | 0 => pure []
  | count + 1 => do
    let some (raw, tail) := SExpReader.readPrefix lexer input | throw "invalid or missing event syntax"
    let (event, labels') ← resolve labels raw
    return (← decodeEvent event) :: (← prefixEvents labels' tail count)

/-- Read the requested prefix of an inline event list. The suffix is left outside the profile. -/
def readPrefix (count : Nat) (text : String) : Except String (List VerifyEvent) :=
  match lexer.next text.toList with
  | .token (.open none () true) input => prefixEvents [] input count
  | _ => throw "expected the outer event list"

end Silmaril.Milawa.Wire
