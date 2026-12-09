module

public import Silmaril.Logic.Smt.SExpr.Defs

/-!
# S-expressions with string literals

`readData` is an opt-in variant of the shared reader `readForms` for formats whose
syntax distinguishes SMT-LIB string literals from symbols, such as Alethe rule
arguments (`:args ("eq-refl" x)`). A string literal and the symbol with the same
characters are different data: `"eq-refl"` reads as `Datum.string "eq-refl"`
and `eq-refl` as `Datum.symbol "eq-refl"`.

A string literal starts with `"` and ends at the next `"` that is not doubled.
Following SMT-LIB 2.6, `""` inside a literal stands for one quote character.
Its content may contain printable ASCII and the whitespace bytes tab, LF and
CR; parentheses and `;` inside a literal are ordinary characters. A closing
quote must be followed by whitespace, a parenthesis, a comment or the end of
input, and an opening quote must not continue a symbol. Everything else
follows `readForms`: non-ASCII bytes and quoted-symbol bars outside comments
reject, as does an unterminated literal.

`readForms` itself is unchanged and still rejects every quote. `Datum.toSE?`
returns the shared tree only when the datum contains no string literal.
-/

@[expose] public section

namespace Silmaril.Logic.Smt

/-- S-expressions whose atoms are symbols or string literals. -/
inductive Datum where
  | symbol (s : String)
  | string (s : String)
  | list (xs : List Datum)
  deriving Inhabited

namespace Datum

mutual

/-- The shared tree of a datum without string literals. -/
def toSE? : Datum → Option SE
  | .symbol s => some (.atom s)
  | .string _ => none
  | .list xs => SE.list <$> toSEList? xs

def toSEList? : List Datum → Option (List SE)
  | [] => some []
  | x :: xs => do return (← toSE? x) :: (← toSEList? xs)

end

mutual

/-- The datum of a shared tree: every atom is a symbol. -/
def ofSE : SE → Datum
  | .atom s => .symbol s
  | .list xs => .list (ofSEList xs)

def ofSEList : List SE → List Datum
  | [] => []
  | x :: xs => ofSE x :: ofSEList xs

end

end Datum

/-- Lexical tokens with string literals. -/
inductive LitTok where
  | lp
  | rp
  | symbol (s : String)
  | string (s : String)

/-- Where the lexer is: between tokens or in a symbol, in a comment, in a string literal, or just
after a quote inside a string literal (the end of the literal or the first half of `""`). -/
inductive LexMode where
  | normal
  | comment
  | string
  | quote

/-- End the current symbol. -/
def flushSymbol (cur : List Char) (acc : List LitTok) : List LitTok :=
  if cur.isEmpty then acc else .symbol (String.ofList cur.reverse) :: acc

/-- Bytes allowed inside a string literal other than the quote: printable ASCII, tab, LF, CR. -/
def stringByte (n : Nat) : Bool :=
  (32 ≤ n && n < 127) || n == 9 || n == 10 || n == 13

/-- Split bytes into tokens. `cur`: the current symbol or literal content, reversed; `acc`: the
tokens so far, reversed. -/
def lexLiterals : List UInt8 → LexMode → (cur : List Char) → (acc : List LitTok) →
    Option (List LitTok)
  | [], .normal, cur, acc | [], .comment, cur, acc => some (flushSymbol cur acc).reverse
  | [], .string, _, _ => none
  | [], .quote, cur, acc => some (.string (String.ofList cur.reverse) :: acc).reverse
  | b :: bs, .comment, cur, acc => lexLiterals bs (if b.toNat == 10 then .normal else .comment) cur acc
  | b :: bs, .string, cur, acc =>
      let n := b.toNat
      if n == 34 then lexLiterals bs .quote cur acc
      else if stringByte n then lexLiterals bs .string (Char.ofNat n :: cur) acc
      else none
  | b :: bs, .quote, cur, acc =>
      let n := b.toNat
      let done := LitTok.string (String.ofList cur.reverse) :: acc
      if n == 34 then lexLiterals bs .string ('"' :: cur) acc                 -- ""
      else if n == 59 then lexLiterals bs .comment [] done                    -- ;
      else if n == 40 then lexLiterals bs .normal [] (.lp :: done)            -- (
      else if n == 41 then lexLiterals bs .normal [] (.rp :: done)            -- )
      else if n == 32 || n == 9 || n == 10 || n == 13 then lexLiterals bs .normal [] done
      else none
  | b :: bs, .normal, cur, acc =>
      let n := b.toNat
      if n == 59 then lexLiterals bs .comment [] (flushSymbol cur acc)       -- ;
      else if n == 40 then lexLiterals bs .normal [] (.lp :: flushSymbol cur acc)
      else if n == 41 then lexLiterals bs .normal [] (.rp :: flushSymbol cur acc)
      else if n == 32 || n == 9 || n == 10 || n == 13 then lexLiterals bs .normal [] (flushSymbol cur acc)
      else if n == 34 then
        if cur.isEmpty then lexLiterals bs .string [] acc else none
      else if n ≥ 128 || n == 124 || n < 32 then none                       -- non-ASCII, |
      else lexLiterals bs .normal (Char.ofNat n :: cur) acc

/-- Build the data from tokens, as `build` does for `SE`. -/
def buildData : List LitTok → List (List Datum) → Option (List Datum)
  | [], [top] => some top.reverse
  | [], _ => none
  | .lp :: ts, stk => buildData ts ([] :: stk)
  | .rp :: ts, cur :: parent :: stk => buildData ts ((Datum.list cur.reverse :: parent) :: stk)
  | .rp :: _, _ => none
  | .symbol a :: ts, cur :: stk => buildData ts ((Datum.symbol a :: cur) :: stk)
  | .string a :: ts, cur :: stk => buildData ts ((Datum.string a :: cur) :: stk)
  | .symbol _ :: _, [] | .string _ :: _, [] => none

/-- The data of a byte string, with string literals kept apart from symbols. -/
def readData (bytes : List UInt8) : Option (List Datum) :=
  lexLiterals bytes .normal [] [] >>= fun ts => buildData ts [[]]

end Silmaril.Logic.Smt
