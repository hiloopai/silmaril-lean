module

public import Silmaril.Languages.Rust.Grammar.MacroRules.Defs

/-! # Checked `macro_rules!` rule bodies over grouped tokens

See [the macro rules contract](../../../../docs/projects/compilers/rust-macro-rules.md)
for the admitted grammar and the pinned compiler probes.
-/

namespace Silmaril.Languages.Rust.Grammar

private def expected (endByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨endByte, endByte⟩ TokenTree.span, none, "expected " ++ what⟩

private def unsupported (span : Span) (what : String) : Diagnostic :=
  ⟨.parse, .unsupported, span, none, what⟩

private def isFragment (spelling : String) : Bool :=
  let name := (rawIdentText spelling).getD spelling
  macroFragmentSpecifiers.contains name

private def parseBinding (endByte : Nat) (dollarSpan nameSpan : Span) (name : String)
    (trees : List TokenTree) : Except Diagnostic (MacroRuleTree × List TokenTree) := do
  if let .leaf _ (.punct ':' .joint) :: .leaf _ (.punct ':' _) :: _ := trees then
    throw (expected endByte trees "`:` before the matcher fragment specifier")
  let .leaf colonSpan (.punct ':' _) :: afterColon := trees
    | throw (expected endByte trees "`:` and a matcher fragment specifier")
  let .leaf fragmentSpan (.word fragment) :: rest := afterColon
    | throw (expected endByte afterColon "matcher fragment specifier")
  unless isFragment fragment do
    throw (unsupported fragmentSpan "unknown matcher fragment specifier")
  return (.binding dollarSpan nameSpan name colonSpan fragmentSpan fragment, rest)

private def parseMetavariable (side : MacroRuleSide) (endByte : Nat) (dollarSpan : Span)
    (trees : List TokenTree) : Except Diagnostic (MacroRuleTree × List TokenTree) := do
  match trees with
  | .leaf nameSpan (.word "crate") :: _ =>
    throw (unsupported ⟨dollarSpan.startByte, nameSpan.endByte⟩ "`$crate` is outside this rule grammar")
  | .leaf nameSpan (.word name) :: rest =>
    match side with
    | .matcher => parseBinding endByte dollarSpan nameSpan name rest
    | .transcriber => return (.reference dollarSpan nameSpan name, rest)
  | .leaf span (.punct '$' _) :: _ =>
    throw (unsupported ⟨dollarSpan.startByte, span.endByte⟩ "dollar escaping is outside this rule grammar")
  | .group .brace _ closeSpan _ :: _ =>
    throw (unsupported ⟨dollarSpan.startByte, closeSpan.endByte⟩ "metavariable expressions are outside this rule grammar")
  | _ => throw (expected endByte trees "a metavariable name or parenthesized repetition after `$`")

private def hasJointEquals (spacing : Spacing) (rest : List TokenTree) : Bool :=
  match spacing, rest with
  | .joint, .leaf _ (.punct '=' _) :: _ => true
  | _, _ => false

private def repetitionOp (trees : List TokenTree) : Option (MacroRepetitionOp × Span × List TokenTree) :=
  match trees with
  -- The grouped lexer splits assignment tokens into leaves.
  | .leaf span (.punct '*' spacing) :: rest =>
    if hasJointEquals spacing rest then none else some (.zeroOrMore, span, rest)
  | .leaf span (.punct '+' spacing) :: rest =>
    if hasJointEquals spacing rest then none else some (.oneOrMore, span, rest)
  | .leaf span (.punct '?' _) :: rest => some (.zeroOrOne, span, rest)
  | _ => none

private def lifetimeSeparator (trees : List TokenTree) :
    Option (MacroRepetitionSeparator × List TokenTree) :=
  match trees with
  | .leaf apostropheSpan (.punct '\'' .joint) :: .leaf nameSpan (.word name) :: rest =>
    if apostropheSpan.endByte = nameSpan.startByte then
      some (.lifetime apostropheSpan nameSpan name, rest)
    else none
  | _ => none

private def repetitionOperatorDescription : String :=
  "macro repetition operator `*`, `+`, or `?`"

private def parseRepetitionSeparator (endByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (MacroRepetitionSeparator × List TokenTree) :=
  match parseCompoundPunctuationPrefix trees with
  | some (punctuation, rest) => .ok (.compound punctuation, rest)
  | none =>
    match lifetimeSeparator trees with
    | some parsed => .ok parsed
    | none =>
      match trees with
      | .leaf span (.punct '$' _) :: _ =>
        .error (unsupported span "dollar separators are outside this rule grammar")
      | .leaf span token :: rest => .ok (.leaf ⟨span, token⟩, rest)
      | _ => .error (expected endByte trees repetitionOperatorDescription)

/-- Read the operator and optional separator after a parenthesized repetition.
Leave the following siblings in source order. -/
public def parseMacroRepetitionTail (endByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option MacroRepetitionSeparator × MacroRepetitionOp × Span × List TokenTree) := do
  if let some (op, span, rest) := repetitionOp trees then
    return (none, op, span, rest)
  let (separator, afterSep) ← parseRepetitionSeparator endByte trees
  let some (op, span, rest) := repetitionOp afterSep
    | throw (expected endByte afterSep repetitionOperatorDescription)
  if op == .zeroOrOne then
    throw ⟨.parse, .expected, separator.span, some span, "`?` repetition takes no separator"⟩
  return (some separator, op, span, rest)

mutual
  private def treeCount : TokenTree → Nat
    | .leaf .. => 1
    | .group _ _ _ children => 1 + forestCount children

  private def forestCount : List TokenTree → Nat
    | [] => 0
    | tree :: rest => treeCount tree + forestCount rest
end

-- Each recursive call descends into a child list or consumes at least one
-- sibling. The number of trees bounds either kind of descent.
private def parseTrees (side : MacroRuleSide) (endByte : Nat) :
    Nat → List TokenTree → Except Diagnostic (List MacroRuleTree)
  | _, [] => .ok []
  | 0, tree :: _ => .error (unsupported tree.span "macro rule recursion budget exhausted")
  | fuel + 1, tree :: rest => do
    let (node, rest) ← match tree, rest with
      | .leaf dollarSpan (.punct '$' _), .group .paren openSpan closeSpan children :: afterGroup => do
        if let .matcher := side then
          if children.isEmpty then
            throw (expected closeSpan.startByte [] "a nonempty matcher repetition")
        let children ← parseTrees side closeSpan.startByte fuel children
        let (sep, op, opSpan, rest) ← parseMacroRepetitionTail endByte afterGroup
        pure (.repetition dollarSpan openSpan closeSpan children sep op opSpan, rest)
      | .leaf dollarSpan (.punct '$' _), rest => parseMetavariable side endByte dollarSpan rest
      | .leaf span token, rest => pure (.token ⟨span, token⟩, rest)
      | .group delimiter openSpan closeSpan children, rest => do
        let children ← parseTrees side closeSpan.startByte fuel children
        pure (.group delimiter openSpan closeSpan children, rest)
    return node :: (← parseTrees side endByte fuel rest)

/-- Parse one group's complete child forest. For a written group, pass the
start byte of its closing delimiter as `closeByte`. -/
public def parseMacroRuleContents (side : MacroRuleSide) (closeByte : Nat)
    (children : List TokenTree) : Except Diagnostic (List MacroRuleTree) :=
  parseTrees side closeByte (forestCount children) children

/-- The production child-forest success premise for the declarative rule envelope. -/
@[expose] public def ParsedMacroRuleContents : MacroRuleContents :=
  fun side closeByte trees result => parseMacroRuleContents side closeByte trees = .ok result

private def parseRuleGroup (side : MacroRuleSide) (endByte : Nat) (what : String)
    (trees : List TokenTree) : Except Diagnostic (MacroRuleGroup × List TokenTree) := do
  let .group delimiter openSpan closeSpan children :: rest := trees
    | throw (expected endByte trees what)
  let children ← parseMacroRuleContents side closeSpan.startByte children
  return (⟨delimiter, openSpan, closeSpan, children⟩, rest)

private def parseRule (endByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (MacroRule × List TokenTree) := do
  let (matcher, afterMatcher) ← parseRuleGroup .matcher endByte "a grouped macro matcher" trees
  let some (⟨.fatArrow, eqSpan, gtSpan, _, none⟩, afterArrow) := parseCompoundPunctuationPrefix afterMatcher
    | throw (expected endByte afterMatcher "joint `=>` after the macro matcher")
  let (transcriber, rest) ← parseRuleGroup .transcriber endByte "a grouped macro transcriber" afterArrow
  return (⟨matcher, eqSpan, gtSpan, transcriber⟩, rest)

private def parseRemainingRules (endByte : Nat) :
    Nat → List TokenTree → List (Span × MacroRule) →
      Except Diagnostic (List (Span × MacroRule) × Option Span)
  | _, [], rev => .ok (rev.reverse, none)
  | _, [.leaf semiSpan (.punct ';' _)], rev => .ok (rev.reverse, some semiSpan)
  | fuel + 1, .leaf semiSpan (.punct ';' _) :: rest, rev => do
    let (rule, rest) ← parseRule endByte rest
    parseRemainingRules endByte fuel rest ((semiSpan, rule) :: rev)
  | 0, tree :: _, _ => .error (unsupported tree.span "macro arm recursion budget exhausted")
  | _ + 1, trees, _ => .error (expected endByte trees "`;` between macro rules")

/-- Opt in to parsing the entire grouped body of an existing item. Header
syntax and item termination belong to the item parser. The result records
structural syntax and unresolved metavariable occurrences. -/
public def parseMacroRulesDefinition (item : MacroRulesItem) : Except Diagnostic MacroRulesDefinition := do
  let endByte := item.payload.closeSpan.startByte
  let (first, rest) ← parseRule endByte item.payload.trees
  let (rest, trailingSemiSpan) ← parseRemainingRules endByte rest.length rest []
  return ⟨item, first, rest, trailingSemiSpan⟩

end Silmaril.Languages.Rust.Grammar
