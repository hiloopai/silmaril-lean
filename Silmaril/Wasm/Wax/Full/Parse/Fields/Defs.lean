module

public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

/-! # Located field lists of Full Wax

The grammar separates plain fields from list syntax and conditional compilation.
All spans are half-open byte ranges. Both branches retain the span from their
own `#` through their closing brace, as prescribed by `lower_fields`.
-/

namespace Silmaril.Wasm.Wax.Full.Parse.Fields

abbrev Field := Located (ModuleField Loc)
abbrev Grammar := List LToken → Field → Prop

/-- Two plain productions. An identifier on the right of an alias denotes either
a built-in value type or a located reference to another alias. -/
inductive Simple : Grammar where
  | alias {a b c d e : Loc} {x y : String} :
      Simple [⟨.type_, a⟩, ⟨.ident x, b⟩, ⟨.equal, c⟩, ⟨.ident y, d⟩, ⟨.semi, e⟩]
        ⟨.typeAlias ⟨x,b⟩ ((valTypeName? y).getD (.alias ⟨y,d⟩)), ⟨a.start,e.stop⟩⟩
  | annotation {a b c d e : Loc} {x : String} :
      Simple [⟨.sharp, a⟩, ⟨.bang, b⟩, ⟨.lbracket, c⟩, ⟨.ident x, d⟩, ⟨.rbracket, e⟩]
        ⟨.moduleAnnotation [{name := x, value := none, guard := none, span := ⟨a.start,e.stop⟩}],
          ⟨a.start,e.stop⟩⟩

/-- Delimiters of `#[if(name)] { ... }`. -/
structure IfGroup where
  hash : Loc
  left : Loc
  kw : Loc
  paren : Loc
  name : Ident
  endParen : Loc
  right : Loc
  brace : Loc
  close : Loc

/-- Delimiters of `#[else] { ... }`. -/
structure ElseGroup where
  hash : Loc
  left : Loc
  kw : Loc
  right : Loc
  brace : Loc
  close : Loc

def IfGroup.tokens (g : IfGroup) (body : List LToken) : List LToken :=
  [⟨.sharp,g.hash⟩, ⟨.lbracket,g.left⟩, ⟨.if_,g.kw⟩, ⟨.lparen,g.paren⟩,
   ⟨.ident g.name.desc,g.name.loc⟩, ⟨.rparen,g.endParen⟩, ⟨.rbracket,g.right⟩,
   ⟨.lbrace,g.brace⟩] ++ body ++ [⟨.rbrace,g.close⟩]

def ElseGroup.tokens (g : ElseGroup) (body : List LToken) : List LToken :=
  [⟨.sharp,g.hash⟩, ⟨.lbracket,g.left⟩, ⟨.else_,g.kw⟩, ⟨.rbracket,g.right⟩,
   ⟨.lbrace,g.brace⟩] ++ body ++ [⟨.rbrace,g.close⟩]

def IfGroup.span (g : IfGroup) : Loc := ⟨g.hash.start,g.close.stop⟩
def ElseGroup.span (g : ElseGroup) : Loc := ⟨g.hash.start,g.close.stop⟩

/-- Arbitrarily nested and interleaved fields. Semicolons disappear before
adjacency is tested, including between a then group and its else group. -/
inductive Body (G : Grammar) : List LToken → Module Loc → Prop where
  | nil : Body G [] []
  | semi {xs fs l} : Body G xs fs → Body G (⟨.semi,l⟩ :: xs) fs
  | plain {xs f ys fs} : G xs f → Body G ys fs → Body G (xs ++ ys) (f :: fs)
  | single (g : IfGroup) {xs t ys fs} : Body G xs t → Body G ys fs →
      Body G (g.tokens xs ++ ys)
        (⟨.conditional (.var g.name) ⟨t,g.span⟩ none, g.span⟩ :: fs)
  | pair (g : IfGroup) (seps : List Loc) (e : ElseGroup) {xs t zs u ys fs} :
      Body G xs t → Body G zs u → Body G ys fs →
      Body G (g.tokens xs ++ (seps.map fun l => ⟨.semi,l⟩) ++ e.tokens zs ++ ys)
        (⟨.conditional (.var g.name) ⟨t,g.span⟩ (some ⟨u,e.span⟩),
          ⟨g.hash.start,e.close.stop⟩⟩ :: fs)

/-- A local implementation law for extending the plain grammar. It quantifies over
every surrounding token array. The linear allowance is internal to the proof,
discharged by the production parser's size calculation for the whole input. -/
def Implements (G : Grammar) : Prop :=
  ∀ {xs f}, G xs f →
    (∃ t rest, xs = t :: rest ∧ startsField? t.tok = true) ∧
    ∀ (ts : Array LToken) (i n : Nat) (suffix : List LToken), 64 * xs.length ≤ n →
      ts.toList.drop i = xs ++ suffix → (moduleField ts n).run i = .ok (.plain f, i + xs.length)

/-- Scalar sequence with byte offsets, calculated from standard UTF-8 widths. -/
def indexed : Nat → List Char → List (Char × Nat)
  | _, [] => []
  | i, c :: cs => (c,i) :: indexed (i + c.utf8Size) cs

def source (cs : List Char) : LexSource :=
  ⟨cs.toArray, ((indexed 0 cs).map Prod.snd).toArray, (cs.flatMap String.utf8EncodeChar).length⟩

/-- Local lexical obligations on the *original* scalar array. Each winning rule
specifies a positive width and the next boundary. Thus identifiers cannot be
split at a convenient prefix, and punctuation must win against longer spellings.
The final EOF is implicit. No lexer run or parser success occurs in this relation. -/
inductive Lexemes (src : LexSource) : Nat → List LToken → Prop where
  | eof {i} : i = src.chars.size → Lex.best src.chars i = some (.eof,0) → Lexemes src i []
  | skip {i n r ts} : r = .white ∨ r = .newline ∨ r = .lineComment →
      0 < n → Lex.best src.chars i = some (r,n) → Lexemes src (i+n) ts → Lexemes src i ts
  | fixed {i n s t ts} : t ≠ .eof → 0 < n → Lex.best src.chars i = some (.fixed s t,n) →
      Lexemes src (i+n) ts → Lexemes src i (⟨t,src.loc i (i+n)⟩ :: ts)
  | ident {i n ts} : 0 < n → Lex.best src.chars i = some (.ident,n) →
      Lex.invalidIdentChar (src.chars.extract i (i+n)).toList = none →
      Lexemes src (i+n) ts → Lexemes src i (⟨.ident (src.text i (i+n)),src.loc i (i+n)⟩ :: ts)
  | int {i n ts} : 0 < n → Lex.best src.chars i = some (.int,n) →
      Lexemes src (i+n) ts → Lexemes src i (⟨.int (src.text i (i+n)),src.loc i (i+n)⟩ :: ts)
  | float {i n ts} : 0 < n → Lex.best src.chars i = some (.float,n) →
      Lexemes src (i+n) ts → Lexemes src i (⟨.float (src.text i (i+n)),src.loc i (i+n)⟩ :: ts)

end Silmaril.Wasm.Wax.Full.Parse.Fields
