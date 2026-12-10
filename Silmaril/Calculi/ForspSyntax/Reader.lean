module

/-!
# Reading Forsp

The tree preserves spellings, including the difference between a tick and the
word `quote`. Ticks occupy **one sibling position**. The two three-object
macros take an adjacent scalar, which can be empty in the C reader.
-/

public section

namespace Silmaril.Calculi.ForspSyntax

inductive Macros where
  | full
  | quoteOnly
  | none
  deriving DecidableEq, Repr

structure Reader where
  macros : Macros := .full
  strings : Bool := false
  deriving DecidableEq, Repr

inductive Prefix where
  | plain
  | pop
  | push
  deriving DecidableEq, Repr

inductive Leaf where
  | scalar (kind : Prefix) (text : String)
  | tick
  | string (text : String)
  deriving DecidableEq, Repr

inductive Token where
  | left
  | right
  | leaf (item : Leaf)
  deriving DecidableEq, Repr

/-- A sequence of sibling forms. `list body rest` is one sublist followed by siblings. -/
inductive Forms where
  | nil
  | leaf (item : Leaf) (rest : Forms)
  | list (body rest : Forms)
  deriving DecidableEq, Repr

inductive ReadError where
  | emptyProgram
  | unclosedList
  | unexpectedClose
  | unclosedString
  deriving DecidableEq, Repr

namespace Lexer

inductive Kind where
  | endOfInput | space | comment | left | right | tick | pop | push | string | ordinary
  deriving DecidableEq, Repr

/-- Only space, tab and LF separate words in the reference reader. -/
@[expose] def classify (r : Reader) : Char → Kind
  | '\x00' => .endOfInput
  | ' ' | '\t' | '\n' => .space
  | ';' => .comment
  | '(' => .left
  | ')' => .right
  | '\'' => if r.macros = .none then .ordinary else .tick
  | '$' => if r.macros = .full then .pop else .ordinary
  | '^' => if r.macros = .full then .push else .ordinary
  | '"' => if r.strings then .string else .ordinary
  | _ => .ordinary

/-- Characters in the pending scalar and completed tokens are held in reverse order. -/
inductive State where
  | scalar (kind : Prefix) (chars : List Char) (tokens : List Token)
  | comment (tokens : List Token)
  | string (chars : List Char) (tokens : List Token)
  | stopped (tokens : List Token)
  | unclosed

@[expose] def gap (ts : List Token) : State := .scalar .plain [] ts

@[expose] def flush (p : Prefix) (cs : List Char) (ts : List Token) : List Token :=
  if p = .plain ∧ cs = [] then ts
  else .leaf (.scalar p (String.ofList cs.reverse)) :: ts

@[expose] def step (r : Reader) (st : State) (c : Char) : State :=
  match st with
  | .scalar p cs ts =>
    match classify r c with
    | .ordinary => .scalar p (c :: cs) ts
    | .endOfInput => .stopped (flush p cs ts)
    | .space => gap (flush p cs ts)
    | .comment => .comment (flush p cs ts)
    | .left => gap (.left :: flush p cs ts)
    | .right => gap (.right :: flush p cs ts)
    | .tick => gap (.leaf .tick :: flush p cs ts)
    | .pop => .scalar .pop [] (flush p cs ts)
    | .push => .scalar .push [] (flush p cs ts)
    | .string => .string [] (flush p cs ts)
  | .comment ts =>
    if c = '\n' then gap ts else if c = '\x00' then .stopped ts else st
  | .string cs ts =>
    if c = '"' then gap (.leaf (.string (String.ofList cs.reverse)) :: ts)
    else if c = '\x00' then .unclosed else .string (c :: cs) ts
  | .stopped _ | .unclosed => st

@[expose] def finish : State → Except ReadError (List Token)
  | .scalar p cs ts => .ok (flush p cs ts).reverse
  | .comment ts | .stopped ts => .ok ts.reverse
  | .string .. | .unclosed => .error .unclosedString

end Lexer

@[expose] def lex (r : Reader) (text : String) : Except ReadError (List Token) :=
  Lexer.finish (text.toList.foldl (Lexer.step r) (Lexer.gap []))

/-- Build siblings right to left, saving the outer suffix at each closing parenthesis. -/
@[expose] def nest : Token → Except ReadError (Forms × List Forms) →
    Except ReadError (Forms × List Forms)
  | _, .error e => .error e
  | .leaf a, .ok (xs, outer) => .ok (.leaf a xs, outer)
  | .right, .ok (xs, outer) => .ok (.nil, xs :: outer)
  | .left, .ok (xs, ys :: outer) => .ok (.list xs ys, outer)
  | .left, .ok (_, []) => .error .unclosedList

@[expose] def parseTokens (ts : List Token) : Except ReadError Forms :=
  match ts.foldr nest (.ok (.nil, [])) with
  | .error e => .error e
  | .ok (xs, []) => .ok xs
  | .ok (_, _ :: _) => .error .unexpectedClose

/-- Read a whole stream. Quote arity is a computation rule, including for thunk bodies. -/
@[expose] def parse (r : Reader) (text : String) : Except ReadError Forms :=
  (lex r text).bind parseTokens

@[expose] def Forms.tokens : Forms → List Token
  | .nil => []
  | .leaf a xs => .leaf a :: xs.tokens
  | .list xs ys => .left :: (xs.tokens ++ .right :: ys.tokens)

@[expose] def Prefix.chars : Prefix → List Char
  | .plain => []
  | .pop => ['$']
  | .push => ['^']

@[expose] def Token.chars : Token → List Char
  | .left => ['(']
  | .right => [')']
  | .leaf .tick => ['\'']
  | .leaf (.scalar k s) => k.chars ++ s.toList
  | .leaf (.string s) => '"' :: (s.toList ++ ['"'])

/-- A canonical spelling with a separator after every token, including empty macro keys. -/
@[expose] def renderTokens (ts : List Token) : String :=
  String.ofList (ts.flatMap fun t => t.chars ++ [' '])

@[expose] def Forms.render (xs : Forms) : String := renderTokens xs.tokens

/-- Lexical restrictions only. Nesting and placement of ticks are unrestricted. -/
@[expose] def Token.Printable (r : Reader) : Token → Prop
  | .left | .right => True
  | .leaf .tick => r.macros ≠ .none
  | .leaf (.scalar k s) =>
    (if k = .plain then s.toList ≠ [] else r.macros = .full) ∧
      ∀ c ∈ s.toList, Lexer.classify r c = .ordinary
  | .leaf (.string s) => r.strings = true ∧ ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\x00'

@[expose] def Forms.Printable (r : Reader) (xs : Forms) : Prop :=
  ∀ t ∈ xs.tokens, t.Printable r

instance (r : Reader) : (t : Token) → Decidable (t.Printable r)
  | .left | .right => isTrue trivial
  | .leaf .tick => inferInstanceAs (Decidable (r.macros ≠ .none))
  | .leaf (.scalar k s) => by unfold Token.Printable; dsimp; infer_instance
  | .leaf (.string s) => by unfold Token.Printable; dsimp; infer_instance

instance (r : Reader) (xs : Forms) : Decidable (xs.Printable r) :=
  inferInstanceAs (Decidable (∀ t ∈ xs.tokens, t.Printable r))

end Silmaril.Calculi.ForspSyntax
