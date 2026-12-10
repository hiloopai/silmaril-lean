module
public import Silmaril.Formats.Lemon.Defs

/-! Reader for the Lemon source profile used by SQLite. The profile and its
differences from Lemon's full source reader are documented in
`docs/projects/databases/sqlite-lemon.md`. -/
namespace Silmaril.Formats.Lemon

private inductive Lexeme where
  | word (text : String)
  | punct (char : Char)
  | arrow
  | compound (separator : Separator) (name : String)
  | quoted (text : String)
  | code (text : String)
  | guardStart (keyword text : String)
  | guardElse (note : String)
  | guardEnd (note : String)
  deriving Repr

private abbrev Read (α State : Type) := State → Except String (α × State)

private def alpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def alnum (c : Char) : Bool := alpha c || ('0' ≤ c && c ≤ '9')
private def nameChar (c : Char) : Bool := alnum c || c == '_'
private def upper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
private def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
private def startsWith (test : Char → Bool) (name : String) : Bool :=
  name.toList.head?.any test

private def isPunctuation (c : Char) : Bool :=
  ['%', '.', '[', ']', '(', ')'].contains c

/-- Consume through a C block comment, including the closing delimiter. -/
private def blockComment (seen : List Char) : Read (List Char) (List Char)
  | '*' :: '/' :: rest => .ok ('/' :: '*' :: seen, rest)
  | c :: rest => blockComment (c :: seen) rest
  | [] => .error "unterminated block comment"

/-- Inside braces, C strings and character literals may contain escapes. -/
private def cQuote (quote : Char) (seen : List Char) : Read (List Char) (List Char)
  | '\\' :: c :: rest => cQuote quote (c :: '\\' :: seen) rest
  | c :: rest =>
    if c == quote then .ok (c :: seen, rest) else cQuote quote (c :: seen) rest
  | [] => .error "unterminated C string or character literal"

private def code (fuel depth : Nat) (seen : List Char) :
    Read String (List Char) := fun input => do
  match fuel, input with
  | n + 1, '}' :: rest =>
    if depth == 0 then return (String.ofList seen.reverse, rest)
    else code n (depth - 1) ('}' :: seen) rest
  | n + 1, '/' :: '*' :: rest =>
    let (seen, rest) ← blockComment ('*' :: '/' :: seen) rest
    code n depth seen rest
  | n + 1, '/' :: '/' :: rest =>
    let (comment, rest) := rest.span (· != '\n')
    code n depth (comment.reverseAux ('/' :: '/' :: seen)) rest
  | n + 1, c :: rest =>
    if c == '\'' || c == '"' then
      let (seen, rest) ← cQuote c (c :: seen) rest
      code n depth seen rest
    else
      code n (if c == '{' then depth + 1 else depth) (c :: seen) rest
  | _, _ => .error "unterminated C block"

/-- The pinned C preprocessor sees control lines before the grammar lexer,
even inside comments and code. This profile rejects such crossings. -/
private def control (afterPercent : List Char) : Option (Lexeme × List Char) := do
  let (keyword, afterKeyword) := afterPercent.span nameChar
  let keyword := String.ofList keyword
  let (text, tail) := afterKeyword.span (· != '\n')
  if (keyword == "if" || keyword == "ifdef" || keyword == "ifndef") &&
      afterKeyword.head? == some ' ' then
    some (.guardStart keyword (String.ofList text), tail)
  else if afterKeyword.head?.any Char.isWhitespace then
    if keyword == "else" then some (.guardElse (String.ofList text), tail)
    else if keyword == "endif" then some (.guardEnd (String.ofList text), tail)
    else none
  else none

private def countControlLines (count : Nat) (margin : Bool) : List Char → Nat
  | [] => count
  | c :: rest =>
    let found := margin && c == '%' && (control rest).isSome
    countControlLines (if found then count + 1 else count) (c == '\n') rest

private def isControl : Lexeme → Bool
  | .guardStart .. | .guardElse .. | .guardEnd .. => true
  | _ => false

private def lex (codeFuel : Nat) (fuel : Nat) (margin : Bool) (seen : List Lexeme) :
    List Char → Except String (List Lexeme)
  | [] => .ok seen.reverse
  | input@(c :: rest) => do
    match fuel with
    | 0 => .error "Lemon lexer fuel exhausted"
    | n + 1 =>
      match input with
      | '/' :: '/' :: tail =>
        lex codeFuel n false seen (tail.dropWhile (· != '\n'))
      | '/' :: '*' :: tail =>
        let (_, tail) ← blockComment [] tail
        lex codeFuel n false seen tail
      | ':' :: ':' :: '=' :: tail => lex codeFuel n false (.arrow :: seen) tail
      | _ =>
        if c.isWhitespace then lex codeFuel n (c == '\n') seen rest
        else if c == '%' && margin then
          match control rest with
          | some (marker, tail) => lex codeFuel n false (marker :: seen) tail
          | none => lex codeFuel n false (.punct '%' :: seen) rest
        else if alnum c then
          let (word, tail) := rest.span nameChar
          lex codeFuel n false (.word (String.ofList (c :: word)) :: seen) tail
        else if (c == '|' || c == '/') && rest.head?.any alpha then
          let (name, tail) := rest.span nameChar
          let sep := if c == '|' then Separator.pipe else Separator.slash
          lex codeFuel n false (.compound sep (String.ofList name) :: seen) tail
        else if c == '"' then
          let (body, tail) := rest.span (· != '"')
          match tail with
          | _ :: tail => lex codeFuel n false (.quoted (String.ofList body) :: seen) tail
          | [] => .error "unterminated quoted declaration argument"
        else if c == '{' then
          let (body, tail) ← code codeFuel 0 [] rest
          lex codeFuel n false (.code body :: seen) tail
        else if isPunctuation c then
          lex codeFuel n false (.punct c :: seen) rest
        else .error s!"unexpected Lemon character {repr c}"

private def condition (fuel : Nat) : Read Condition (List Char) := fun input => do
  let input := input.dropWhile Char.isWhitespace
  match fuel, input with
  | n + 1, _ :: _ =>
    let (nots, tail) := input.span (fun c => c == '!' || c.isWhitespace)
    let (atom, tail) ← match tail with
      | '(' :: rest => do
        let (test, tail) ← condition n rest
        match tail with
        | ')' :: tail => pure (test, tail)
        | _ => .error "expected ')' in Lemon condition"
      | _ =>
        let (name, tail) := tail.span nameChar
        if name.head?.any alpha then pure (.macro (String.ofList name), tail)
        else .error "expected macro name in Lemon condition"
    let atom := nots.foldl (fun test c => if c == '!' then .not test else test) atom
    match tail.dropWhile Char.isWhitespace with
    | '&' :: '&' :: rest =>
      let (right, tail) ← condition n rest
      return (.and atom right, tail)
    | '|' :: '|' :: rest =>
      let (right, tail) ← condition n rest
      return (.or atom right, tail)
    | tail => return (atom, tail)
  | _, _ => .error "incomplete Lemon condition"

private def readGuard (keyword text : String) : Except String Guard := do
  let chars := text.toList
  if keyword == "if" then
    let (test, tail) ← condition chars.length chars
    if tail.isEmpty then return .ifExpr test
    else .error s!"trailing text in Lemon condition: {text}"
  else
    let (name, tail) := (chars.dropWhile Char.isWhitespace).span nameChar
    if name.head?.any alpha && tail.all Char.isWhitespace then
      let name := String.ofList name
      return if keyword == "ifdef" then .ifdef name else .ifndef name
    else .error s!"expected one macro after %{keyword}: {text}"

/-- At a conditional boundary the caller consumes the matching marker. A
period is left unconsumed for a token-list caller. -/
private def guarded {α : Type} (readItem : Read α (List Lexeme)) (fuel : Nat)
    (seen : List (Guarded α)) : Read (List (Guarded α)) (List Lexeme) := fun input => do
  match fuel, input with
  | _, [] | _, .guardElse _ :: _ | _, .guardEnd _ :: _ | _, .punct '.' :: _ =>
    return (seen.reverse, input)
  | n + 1, .guardStart key test :: rest =>
    let guard ← readGuard key test
    let (yes, tail) ← guarded readItem n [] rest
    let (no, tail) ← match tail with
      | .guardElse note :: tail => do
        let (no, tail) ← guarded readItem n [] tail
        pure (some (note, no), tail)
      | _ => pure (none, tail)
    match tail with
    | .guardEnd note :: tail => guarded readItem n (.branch guard yes no note :: seen) tail
    | _ => .error s!"expected %endif for %{key}{test}"
  | n + 1, _ =>
    let (item, tail) ← readItem input
    guarded readItem n (.item item :: seen) tail
  | 0, _ => .error "Lemon grammar reader fuel exhausted"

private def readName (test : Char → Bool) (kind : String) : Read String (List Lexeme)
  | .word name :: tail =>
    if startsWith test name then .ok (name, tail)
    else .error s!"expected {kind}, got {name}"
  | _ => .error s!"expected {kind}"

private def terminal := readName upper "terminal name"
private def nonterminal := readName lower "nonterminal name"

private def classMember : Read ClassMember (List Lexeme)
  | .compound sep name :: tail =>
    if startsWith upper name then .ok (⟨name, some sep⟩, tail)
    else .error s!"expected terminal in token class: {name}"
  | ts => do
    let (name, tail) ← terminal ts
    return (⟨name, none⟩, tail)

private def punct (expected : Char) : List Lexeme → Except String (List Lexeme)
  | .punct c :: tail => if c == expected then .ok tail else .error s!"expected '{expected}'"
  | _ => .error s!"expected '{expected}'"

private def members {α : Type} (fuel : Nat) (readItem : Read α (List Lexeme)) (ts : List Lexeme) :
    Except String (List (Guarded α) × List Lexeme) := do
  let (items, tail) ← guarded readItem fuel [] ts
  return (items, ← punct '.' tail)

private def alias : Read (Option String) (List Lexeme)
  | .punct '(' :: rest => do
    let (name, tail) ← readName alpha "alias" rest
    return (some name, ← punct ')' tail)
  | ts => .ok (none, ts)

private def alternatives (seen : List (Separator × String)) :
    Read (List (Separator × String)) (List Lexeme)
  | .compound sep name :: rest =>
    if startsWith upper name then alternatives ((sep, name) :: seen) rest
    else .error s!"expected terminal after compound separator: {name}"
  | ts => .ok (seen.reverse, ts)

private def rhs (fuel : Nat) (seen : List Slot) : Read (List Slot) (List Lexeme)
  | .punct '.' :: rest => .ok (seen.reverse, rest)
  | ts => do
    match fuel with
    | 0 => .error "unterminated RHS"
    | n + 1 =>
      let (head, rest) ← readName alpha "RHS symbol or '.'" ts
      let (alts, rest) ← alternatives [] rest
      let (binding, rest) ← alias rest
      rhs n (⟨head, alts, binding⟩ :: seen) rest

private def readRule (fuel : Nat) : Read Rule (List Lexeme) := fun ts => do
  let (lhs, rest) ← nonterminal ts
  let (binding, rest) ← alias rest
  let .arrow :: rest := rest | .error s!"expected ::= after {lhs}"
  let (symbols, tail) ← rhs fuel [] rest
  let (prec, tail) ← match tail with
    | .punct '[' :: tail => do
      let (name, tail) ← terminal tail
      pure (some name, ← punct ']' tail)
    | _ => pure (none, tail)
  let (action, tail) := match tail with
    | .code "NEVER-REDUCE" :: tail => (some .neverReduce, tail)
    | .code body :: tail => (some (.code body), tail)
    | _ => (none, tail)
  return (⟨⟨lhs, binding⟩, symbols, prec, action⟩, tail)

private def argument : Read Argument (List Lexeme)
  | .word name :: rest => .ok (.bare name, rest)
  | .quoted text :: rest => .ok (.quoted text, rest)
  | .code body :: rest => .ok (.braced body, rest)
  | _ => .error "expected bare, quoted, or braced declaration argument"

private def argumentDirective : String → Option (Argument → Directive)
  | "name" => some (.setting .name)
  | "token_prefix" => some (.setting .tokenPrefix)
  | "token_type" => some (.setting .tokenType)
  | "default_type" => some (.setting .defaultType)
  | "extra_argument" => some (.setting .extraArgument)
  | "extra_context" => some (.setting .extraContext)
  | "stack_size" => some (.setting .stackSize)
  | "stack_size_limit" => some (.setting .stackSizeLimit)
  | "realloc" => some (.setting .realloc)
  | "free" => some (.setting .free)
  | "include" => some (.hook .include)
  | "code" => some (.hook .code)
  | "syntax_error" => some (.hook .syntaxError)
  | "stack_overflow" => some (.hook .stackOverflow)
  | "parse_accept" => some (.hook .parseAccept)
  | "parse_failure" => some (.hook .parseFailure)
  | "token_destructor" => some (.hook .tokenDestructor)
  | "default_destructor" => some (.hook .defaultDestructor)
  | _ => none

private def readDirective (fuel : Nat) (name : String) : Read Directive (List Lexeme) := fun ts => do
  match name with
  | "token" => do
    let (tokens, rest) ← members fuel terminal ts
    return (.token tokens, rest)
  | "token_class" => do
    let (className, rest) ← nonterminal ts
    let (tokens, rest) ← members fuel classMember rest
    return (.tokenClass className tokens, rest)
  | "fallback" => do
    let (target, rest) ← terminal ts
    let (tokens, rest) ← members fuel terminal rest
    return (.fallback target tokens, rest)
  | "wildcard" => do
    let (token, rest) ← terminal ts
    return (.wildcard token, ← punct '.' rest)
  | "left" | "right" | "nonassoc" => do
    let assoc := if name == "left" then Associativity.left
      else if name == "right" then .right else .nonassoc
    let (tokens, rest) ← members fuel terminal ts
    return (.precedence assoc tokens, rest)
  | "type" | "destructor" => do
    let (symbol, rest) ← readName alpha "symbol name" ts
    let (arg, rest) ← argument rest
    return ((if name == "type" then .type symbol arg else .destructor symbol arg), rest)
  | "start_symbol" => do
    let (symbol, rest) ← nonterminal ts
    return (.startSymbol symbol, rest)
  | _ => do
    let some ctor := argumentDirective name | .error s!"unsupported Lemon directive %{name}"
    let (arg, rest) ← argument ts
    return (ctor arg, rest)

private def readItem (fuel : Nat) : Read Item (List Lexeme)
  | .punct '%' :: .word name :: rest => do
    let (directive, tail) ← readDirective fuel name rest
    return (.directive directive, tail)
  | ts => do
    let (rule, tail) ← readRule fuel ts
    return (.rule rule, tail)

/-- Read both branches of every conditional in the supported source profile.
Malformed or unsupported grammar syntax produces an error. -/
public def Source.read (text : String) : Except String Source := do
  let chars := text.toList
  if chars.any (fun c => c.toNat == 0) then throw "NUL in Lemon source"
  let ts ← lex chars.length chars.length true [] chars
  unless ts.countP isControl == countControlLines 0 true chars do
    throw "Lemon conditional line crosses a comment or payload"
  let fuel := ts.length
  let (items, tail) ← guarded (readItem fuel) fuel [] ts
  if tail.isEmpty then return ⟨items⟩
  else .error "unexpected conditional marker or period at top level"

/-- Read ordered source chunks that start at a line boundary and contain
complete top-level items, including any guarded arms and attached actions. -/
public def Source.readChunks (chunks : List String) : Except String Source := do
  let parsed ← chunks.mapM Source.read
  return ⟨parsed.flatMap (·.items)⟩

end Silmaril.Formats.Lemon
