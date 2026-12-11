module

public import Silmaril.Wasm.Wax.Full.Token.Defs
public import Silmaril.Wasm.Wax.Full.Identifier.Defs

@[expose] public section

/-! # Wax lexer (full layer)

An executable transcription of the lexical layer of Wax `v0.3.0` (commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `decodeUtf8` is the decoder behind `Sedlexing.Utf8.from_string`
  (`src/lib-utils/parsing.ml`, `initialize_lexing`): sedlex's `Utf8.Helper`, which accepts
  exactly RFC 3629 UTF-8. A lead byte `C0`/`C1` or `F5`–`FF`, a stray continuation byte, a
  truncated sequence, an overlong form, an encoded surrogate (`ED A0 80`…) or a scalar above
  `U+10FFFF` is rejected with upstream's "Input file contains malformed UTF-8 byte sequences".
  Checked against the released `wax-linux-x86_64` 0.3.0 binary (`wax format`, which only
  parses): all of these inputs are rejected wherever they occur, comments and string literals
  included. `NUL` inside a comment, noncharacters such as `U+FFFE` and `U+10FFFF` are
  accepted. A leading byte-order mark decodes to `U+FEFF`, which the lexer then rejects as
  "Unexpected character" (not `XID_Start`), as upstream does.
* `lex` is `src/lib-wax/lexer.ml`. That lexer is a sedlex automaton: at each position the
  longest match of any rule wins, ties going to the earlier rule. Here each rule of
  `token_rec` reports the length of its longest match (`Rule`, `ruleMatch`), and `step` picks
  the winner the same way, then runs the rule's action. The sub-lexers `comment_rec` and
  `string` are transcribed as direct scanners; their rules never overlap in a way that
  longest-match would resolve differently from a left-to-right scan (documented on each).

Positions are indices into the decoded scalar array; every token and error carries the byte
range `[start, stop)` of the source, as `Sedlexing.lexing_bytes_positions` reports.

Upstream lexes lazily, on parser demand; `lex` consumes the whole input first. The lexer takes
no feedback from the parser, so the accepted inputs are the same (see
`docs/projects/wasm/wasm-wax-full.md`). Only diagnostics can differ: decoding runs first, so when
an input has a malformed byte sequence *and* an earlier lexical error, `lex` reports the UTF-8
error where upstream reports the earlier one, and upstream locates a UTF-8 error at the start
of the token being read rather than at the offending byte. Every other lexical error has
upstream's message and start offset.
-/

namespace Silmaril.Wasm.Wax.Full

/-- A lexical (or UTF-8 decoding) error, located by byte offsets. -/
structure LexError where
  loc : Loc
  message : String
  deriving DecidableEq, Repr, Inhabited

/-! ## UTF-8 decoding (`Sedlexing.Utf8.Helper`) -/

namespace Utf8

/-- The upstream message for any decoding failure. -/
def malformed : String := "Input file contains malformed UTF-8 byte sequences"

/-- `Helper.width`: the sequence length announced by a lead byte. -/
def width (b : Nat) : Option Nat :=
  if b ≤ 0x7f then some 1
  else if 0xc0 ≤ b && b ≤ 0xdf then some 2
  else if 0xe0 ≤ b && b ≤ 0xef then some 3
  else if 0xf0 ≤ b && b ≤ 0xf7 then some 4
  else none

/-- Whether a byte lies in `[lo, hi]`. -/
def inRange (b lo hi : Nat) : Bool := lo ≤ b && b ≤ hi

/-- `Helper.check_two`. -/
def checkTwo (n1 n2 : Nat) : Option Nat :=
  if inRange n1 0xc2 0xdf && inRange n2 0x80 0xbf then
    some (((n1 % 0x20) <<< 6) ||| (n2 % 0x40))
  else none

/-- `Helper.check_three`, surrogates rejected. -/
def checkThree (n1 n2 n3 : Nat) : Option Nat :=
  let ok :=
    if n1 == 0xe0 then inRange n2 0xa0 0xbf && inRange n3 0x80 0xbf
    else inRange n1 0xe1 0xef && inRange n2 0x80 0xbf && inRange n3 0x80 0xbf
  let p := ((n1 % 0x10) <<< 12) ||| ((n2 % 0x40) <<< 6) ||| (n3 % 0x40)
  if ok && !(0xd800 ≤ p && p ≤ 0xdfff) then some p else none

/-- `Helper.check_four`. -/
def checkFour (n1 n2 n3 n4 : Nat) : Option Nat :=
  let ok :=
    if n1 == 0xf0 then inRange n2 0x90 0xbf && inRange n3 0x80 0xbf && inRange n4 0x80 0xbf
    else if n1 == 0xf4 then
      inRange n2 0x80 0x8f && inRange n3 0x80 0xbf && inRange n4 0x80 0xbf
    else inRange n1 0xf1 0xf3 && inRange n2 0x80 0xbf && inRange n3 0x80 0xbf
      && inRange n4 0x80 0xbf
  if ok then
    some (((n1 % 0x08) <<< 18) ||| ((n2 % 0x40) <<< 12) ||| ((n3 % 0x40) <<< 6)
      ||| (n4 % 0x40))
  else none

/-- `Helper.next s i w`: the scalar of the `w`-byte sequence at `i`, if well formed. -/
def next (b : ByteArray) (i w : Nat) : Option Nat :=
  if i + w ≤ b.size then
    let n := fun k => (b.get! (i + k)).toNat
    match w with
    | 1 => some (n 0)
    | 2 => checkTwo (n 0) (n 1)
    | 3 => checkThree (n 0) (n 1) (n 2)
    | 4 => checkFour (n 0) (n 1) (n 2) (n 3)
    | _ => none
  else none

end Utf8

/-- Decode a whole source as sedlex does, pairing each scalar with its starting byte offset. -/
def decodeUtf8 (b : ByteArray) : Except LexError (Array (Char × Nat)) :=
  go 0 #[]
where
  /-- Decode from byte offset `i`. -/
  go (i : Nat) (acc : Array (Char × Nat)) : Except LexError (Array (Char × Nat)) :=
    if h : i < b.size then
      let fail : Except LexError (Array (Char × Nat)) :=
        .error ⟨⟨i, i + 1⟩, Utf8.malformed⟩
      match Utf8.width (b.get i h).toNat with
      | none => fail
      | some w =>
        match Utf8.next b i w with
        | none => fail
        | some c =>
          if 0 < w then go (i + w) (acc.push (Char.ofNat c, i)) else fail
    else .ok acc
  termination_by b.size - i
  decreasing_by omega

/-! ## Regular expressions (the sedlex patterns of `lexer.ml`)

A pattern maps a start index to the list of indices where a match can end. Only the numeric
literal patterns use this engine; they are short, so the list representation is adequate. -/

/-- A pattern over the decoded source. -/
abbrev Re := Array Char → Nat → List Nat

namespace Re

/-- One scalar satisfying `p`. -/
def sat (p : Char → Bool) : Re := fun cs i =>
  if h : i < cs.size then (if p cs[i] then [i + 1] else []) else []

/-- A literal string. -/
def lit (s : String) : Re := fun cs i =>
  let l := s.toList
  if (List.range l.length).all (fun k => cs[i + k]? == l[k]?) then [i + l.length] else []

/-- Sequence. -/
def seq (a b : Re) : Re := fun cs i => ((a cs i).flatMap (b cs)).eraseDups

/-- Alternative. -/
def alt (a b : Re) : Re := fun cs i => (a cs i ++ b cs i).eraseDups

/-- The empty pattern. -/
def eps : Re := fun _ i => [i]

/-- `Opt`. -/
def opt (a : Re) : Re := alt eps a

/-- `Star`: iterate `a` from the reached positions until nothing new is reached. -/
def star (a : Re) : Re := fun cs i => loop cs (cs.size + 1) [i] [i]
where
  /-- Breadth-first closure with fuel (each round adds at least one new position). -/
  loop (cs : Array Char) : Nat → List Nat → List Nat → List Nat
    | 0, reached, _ => reached
    | fuel + 1, reached, frontier =>
      let new := ((frontier.flatMap (a cs)).eraseDups).filter (fun j => !reached.contains j)
      if new.isEmpty then reached else loop cs fuel (reached ++ new) new

/-- `Plus`. -/
def plus (a : Re) : Re := seq a (star a)

/-- The longest match length at `i`, if any. -/
def longest (r : Re) (cs : Array Char) (i : Nat) : Option Nat :=
  (r cs i).foldl (fun acc j => some (max (acc.getD 0) (j - i))) none

end Re

namespace Lex

open Re

/-- `digit`. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `hexdigit`. -/
def isHexDigit (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- `sign = Opt ('+' | '-')`. -/
def sign : Re := opt (sat (fun c => c == '+' || c == '-'))

/-- `num = digit, Star (Opt '_', digit)`. -/
def num : Re := seq (sat isDigit) (star (seq (opt (lit "_")) (sat isDigit)))

/-- `hexnum = hexdigit, Star (Opt '_', hexdigit)`. -/
def hexnum : Re := seq (sat isHexDigit) (star (seq (opt (lit "_")) (sat isHexDigit)))

/-- `int = num | "0x", hexnum`. -/
def int : Re := alt num (seq (lit "0x") hexnum)

/-- `decfloat`. -/
def decfloat : Re :=
  alt
    (seq num (seq (opt (seq (lit ".") (opt num)))
      (seq (sat (fun c => c == 'e' || c == 'E')) (seq sign num))))
    (seq num (seq (lit ".") (opt num)))

/-- `hexfloat`. -/
def hexfloat : Re :=
  alt
    (seq (lit "0x") (seq hexnum (seq (opt (seq (lit ".") (opt hexnum)))
      (seq (sat (fun c => c == 'p' || c == 'P')) (seq sign num)))))
    (seq (lit "0x") (seq hexnum (seq (lit ".") (opt hexnum))))

/-- `float = decfloat | hexfloat | "nan:0x", hexnum`. -/
def float : Re := alt decfloat (alt hexfloat (seq (lit "nan:0x") hexnum))

/-- `id_start_c`: ASCII letters and every non-ASCII scalar (the coarse rule). -/
def idStart (c : Char) : Bool := Identifier.asciiStart c || 0x80 ≤ c.toNat

/-- `id_cont_c`. -/
def idCont (c : Char) : Bool := Identifier.asciiCont c || 0x80 ≤ c.toNat

/-- A control character as excluded from strings and characters: `0 .. 31 | 0x7f`. -/
def isControl (c : Char) : Bool := c.toNat ≤ 31 || c.toNat == 0x7f

/-- `Sub (any, (0 .. 31 | 0x7f | '"' | '\\'))`. -/
def isStringChar (c : Char) : Bool := !isControl c && c != '"' && c != '\\'

/-- The punctuation and keyword rules of `token_rec`, with their tokens. Among fixed strings
two different spellings never tie, so only their precedence over `int`, `float` and `ident`
matters, which `Rule` order gives. -/
def fixedTokens : List (String × Token) := [
   (";", .semi), ("#", .sharp), ("?", .questionmark), ("(", .lparen), (")", .rparen),
   ("{", .lbrace), ("}", .rbrace), ("[", .lbracket), ("]", .rbracket), (",", .comma),
   (":", .colon), ("::", .coloncolon), ("->", .arrow), ("=>", .fatarrow), ("=", .equal),
   (":=", .colonequal), ("@", .at_), ("'", .quote), (".", .dot), ("..", .dotdot), ("!", .bang),
   ("+", .plus), ("++", .plusplus), ("+=", .plusequal), ("-", .minus), ("-=", .minusequal),
   ("*", .star), ("*=", .starequal), ("/", .slash), ("/=", .slashequal), ("/s", .slashs),
   ("/s=", .slashsequal), ("/u", .slashu), ("/u=", .slashuequal), ("%s", .percents),
   ("%s=", .percentsequal), ("%u", .percentu), ("%u=", .percentuequal), ("&", .ampersand),
   ("&=", .ampersandequal), ("|", .pipe), ("|=", .pipeequal), ("^", .caret), ("^=", .caretequal),
   ("<<", .shl), ("<<=", .shlequal), (">>s", .shrs), (">>s=", .shrsequal), (">>u", .shru),
   (">>u=", .shruequal), ("==", .equalequal), ("!=", .bangequal), (">", .gt), (">s", .gts),
   (">u", .gtu), ("<", .lt), ("<s", .lts), ("<u", .ltu), (">=", .ge), (">=s", .ges),
   (">=u", .geu), ("<=", .le), ("<=s", .les), ("<=u", .leu), ("_", .underscore), ("inf", .inf),
   ("nan", .nan), ("fn", .fn), ("tag", .tag), ("mut", .mut_), ("type", .type_), ("rec", .rec_),
   ("open", .open_), ("nop", .nop), ("unreachable", .unreachable), ("null", .null_), ("do", .do_),
   ("while", .while_), ("loop", .loop), ("if", .if_), ("else", .else_), ("const", .const),
   ("let", .let_), ("as", .as), ("is", .is), ("become", .become), ("br", .br), ("br_if", .brIf),
   ("br_table", .brTable), ("return", .return_), ("throw", .throw), ("throw_ref", .throwRef),
   ("br_on_cast", .brOnCast), ("br_on_cast_fail", .brOnCastFail), ("br_on_null", .brOnNull),
   ("br_on_non_null", .brOnNonNull), ("try", .try_), ("try_legacy", .tryLegacy),
   ("catch", .catch_), ("cont", .cont), ("suspend", .suspend), ("on", .on_),
   ("dispatch", .dispatch), ("match", .match_), ("memory", .memory), ("data", .data),
   ("table", .table), ("elem", .elem), ("pagesize", .pagesize), ("shared", .shared),
   ("descriptor", .descriptor), ("describes", .describes), ("import", .import_)]

/-- The rules of `token_rec`, in upstream order. -/
inductive Rule where
  | white | newline | lineComment | blockComment
  | fixed (spelling : String) (tok : Token)
  | int | float | ident | string
  | charPlain | charEscape | charUnicode | charHex
  | eof | complX | any
  deriving Inhabited

/-- All rules, in the order of `lexer.ml` (earlier wins a tie). -/
def rules : List Rule :=
  [.white, .newline, .lineComment, .blockComment] ++ fixedTokens.map (fun (s, t) => .fixed s t)
    ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode, .charHex,
        .eof, .complX, .any]

/-- The length of the greedy `hexnum` at `i` (`0` if none). Greedy is the longest match:
a `hexnum` can only stop before a non-hex-digit, or before `_` not followed by one. -/
def hexnumLen (cs : Array Char) (i : Nat) : Nat := (Re.longest hexnum cs i).getD 0

/-- Run length of scalars satisfying `p` from `i`. -/
def runLen (p : Char → Bool) (cs : Array Char) (i : Nat) : Nat :=
  go i 0
where
  /-- Count from `j`. -/
  go (j n : Nat) : Nat :=
    if h : j < cs.size then (if p cs[j] then go (j + 1) (n + 1) else n) else n
  termination_by cs.size - j

/-- The longest match of a rule at `i` (`none` if it does not match). -/
def ruleMatch (cs : Array Char) (i : Nat) : Rule → Option Nat
  | .white =>
    let n := runLen (fun c => c == ' ' || c == '\t') cs i
    if n > 0 then some n else none
  | .newline =>
    if cs[i]? == some '\r' then (if cs[i + 1]? == some '\n' then some 2 else some 1)
    else if cs[i]? == some '\n' then some 1 else none
  | .lineComment =>
    -- `"//", Star linechar, (newline | eof)`
    if cs[i]? == some '/' && cs[i + 1]? == some '/' then
      let n := 2 + runLen (fun c => c != '\n' && c != '\r') cs (i + 2)
      let j := i + n
      if cs[j]? == some '\r' then (if cs[j + 1]? == some '\n' then some (n + 2) else some (n + 1))
      else if cs[j]? == some '\n' then some (n + 1)
      else some n  -- at end of input
    else none
  | .blockComment => if cs[i]? == some '/' && cs[i + 1]? == some '*' then some 2 else none
  | .fixed s _ => (Re.lit s cs i).head?.map (· - i)
  | .int => Re.longest int cs i
  | .float => Re.longest float cs i
  | .ident =>
    match cs[i]? with
    | some c =>
      if idStart c then some (1 + runLen idCont cs (i + 1))
      else if c == '_' then
        let n := runLen idCont cs (i + 1)
        if n > 0 then some (1 + n) else none
      else none
    | none => none
  | .string => if cs[i]? == some '"' then some 1 else none
  | .charPlain =>
    match cs[i]?, cs[i + 1]?, cs[i + 2]? with
    | some '\'', some c, some '\'' => if isStringChar c then some 3 else none
    | _, _, _ => none
  | .charEscape =>
    match cs[i]?, cs[i + 1]?, cs[i + 2]?, cs[i + 3]? with
    | some '\'', some '\\', some c, some '\'' =>
      if c == 't' || c == 'n' || c == 'r' || c == '\'' || c == '"' || c == '\\' then some 4
      else none
    | _, _, _, _ => none
  | .charUnicode =>
    if (Re.lit "'\\u{" cs i).isEmpty then none
    else
      let n := hexnumLen cs (i + 4)
      if n > 0 && cs[i + 4 + n]? == some '}' && cs[i + 5 + n]? == some '\'' then some (n + 6)
      else none
  | .charHex =>
    match cs[i]?, cs[i + 1]?, cs[i + 2]?, cs[i + 3]?, cs[i + 4]?, cs[i + 5]? with
    | some '\'', some '\\', some 'x', some a, some b, some '\'' =>
      if isHexDigit a && isHexDigit b then some 6 else none
    | _, _, _, _, _, _ => none
  | .eof => if i = cs.size then some 0 else none
  | .complX => match cs[i]? with
    | some c => if c != 'x' then some 1 else none
    | none => none
  | .any => if i < cs.size then some 1 else none

/-- The winning rule at `i`: the longest match, the earliest rule on a tie. -/
def best (cs : Array Char) (i : Nat) : Option (Rule × Nat) :=
  rules.foldl (fun acc r =>
    match ruleMatch cs i r, acc with
    | some n, none => some (r, n)
    | some n, some (_, m) => if n > m then some (r, n) else acc
    | none, _ => acc) none

/-- The value of a hexadecimal digit. -/
def hexVal (c : Char) : Nat :=
  if isDigit c then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

/-- `Unicode.scalar_of_hex` on a `hexnum` (underscores allowed, as `int_of_string` allows
them): the scalar if the value is a Unicode scalar value. Values beyond OCaml's integer range
are rejected by `int_of_string_opt` and values above `U+10FFFF` by `Uchar.is_valid`; both are
"not a scalar" here. -/
def scalarOfHex (ds : List Char) : Option Char :=
  let v := ds.foldl (fun acc c => if c == '_' then acc else acc * 16 + hexVal c) 0
  if v ≤ 0x10ffff && !(0xd800 ≤ v && v ≤ 0xdfff) then some (Char.ofNat v) else none

/-- The UTF-8 bytes of a scalar (`Buffer.add_utf_8_uchar` / a lexeme copied verbatim). -/
def utf8Bytes (c : Char) : List UInt8 := (String.singleton c).toUTF8.toList

end Lex

/-- The source being lexed: decoded scalars, their byte offsets, and the total length. -/
structure LexSource where
  chars : Array Char
  offsets : Array Nat
  size : Nat

namespace LexSource

/-- Byte offset of scalar index `i` (`size` at the end). -/
def off (s : LexSource) (i : Nat) : Nat := s.offsets[i]?.getD s.size

/-- Byte range of scalar indices `[i, j)`. -/
def loc (s : LexSource) (i j : Nat) : Loc := ⟨s.off i, s.off j⟩

/-- The scalars `[i, j)` as a string. -/
def text (s : LexSource) (i j : Nat) : String := String.ofList ((s.chars.extract i j).toList)

/-- An error at scalar range `[i, j)`. -/
def err {α} (s : LexSource) (i j : Nat) (msg : String) : Except LexError α :=
  .error ⟨s.loc i j, msg⟩

end LexSource

namespace Lex

/-- `comment_rec` after an opening `/*`, from scalar `i` with `depth` open comments: the index
just past the closing `*/`. Its rules are `"*/"`, `"/*"`, `'*' | '/'` and a run of other
scalars; the two-scalar delimiters never overlap the single-scalar rules on a longer match, so
scanning left to right finds the same matches. Running out of input is "Malformed comment". -/
def comment (src : LexSource) (start : Nat) : Nat → Nat → Except LexError Nat
  | i, depth =>
    let cs := src.chars
    if h : i < cs.size then
      if cs[i] == '*' && cs[i + 1]? == some '/' then
        if depth ≤ 1 then .ok (i + 2) else comment src start (i + 2) (depth - 1)
      else if cs[i] == '/' && cs[i + 1]? == some '*' then comment src start (i + 2) (depth + 1)
      else comment src start (i + 1) depth
    else src.err i i "Malformed comment."
  termination_by i => src.chars.size - i
  decreasing_by all_goals (have : i < src.chars.size := h; omega)

/-- `string` after the opening `"`, from scalar `i`: the decoded bytes and the index past the
closing quote. The rules (a run of plain scalars, the six simple escapes, `\xHH`, `\u{hexnum}`)
are disjoint by their first scalars, so a left-to-right scan matches sedlex. Anything else (a
control character, a bad escape, the end of input) is "Malformed string"; a `\u{…}` that is
not a scalar value is "Malformed Unicode escape". -/
def string (src : LexSource) : Nat → Array UInt8 → Except LexError (Array UInt8 × Nat)
  | i, acc =>
    let cs := src.chars
    if h : i < cs.size then
      let c := cs[i]
      if c == '"' then .ok (acc, i + 1)
      else if isStringChar c then string src (i + 1) (acc ++ (utf8Bytes c).toArray)
      else if c == '\\' then
        match cs[i + 1]? with
        | some 't' => string src (i + 2) (acc.push 9)
        | some 'n' => string src (i + 2) (acc.push 10)
        | some 'r' => string src (i + 2) (acc.push 13)
        | some '\'' => string src (i + 2) (acc.push 39)
        | some '"' => string src (i + 2) (acc.push 34)
        | some '\\' => string src (i + 2) (acc.push 92)
        | some 'x' =>
          match cs[i + 2]?, cs[i + 3]? with
          | some a, some b =>
            if isHexDigit a && isHexDigit b then
              string src (i + 4) (acc.push (hexVal a * 16 + hexVal b).toUInt8)
            else src.err i (i + 1) "Malformed string."
          | _, _ => src.err i (i + 1) "Malformed string."
        | some 'u' =>
          let n := hexnumLen cs (i + 3)
          if cs[i + 2]? == some '{' && n > 0 && cs[i + 3 + n]? == some '}' then
            match scalarOfHex (cs.extract (i + 3) (i + 3 + n)).toList with
            | some u => string src (i + 4 + n) (acc ++ (utf8Bytes u).toArray)
            | none => src.err i (i + 4 + n) "Malformed Unicode escape."
          else src.err i (i + 1) "Malformed string."
        | _ => src.err i (i + 1) "Malformed string."
      else src.err i (i + 1) "Malformed string."
    else src.err i i "Malformed string."
  termination_by i => src.chars.size - i
  decreasing_by all_goals (have : i < src.chars.size := h; omega)

/-- `invalid_identifier_char`: the index (relative to the identifier) of the first scalar
that is not allowed, checking non-ASCII scalars against `XID_Start` (first) or
`XID_Continue` (rest). -/
def invalidIdentChar (ident : List Char) : Option Nat :=
  go ident 0 true
where
  /-- Check from relative index `k`. -/
  go : List Char → Nat → Bool → Option Nat
    | [], _, _ => none
    | c :: rest, k, first =>
      let ok := c.toNat < 0x80 ||
        (if first then Identifier.isXidStart c.toNat else Identifier.isXidContinue c.toNat)
      if ok then go rest (k + 1) false else some k

/-- One step of `token_rec` at scalar `i`: `none` for skipped trivia, `some tok` for a token,
together with the index after it. -/
def step (src : LexSource) (i : Nat) : Except LexError (Option LToken × Nat) :=
  let cs := src.chars
  match best cs i with
  | none => src.err i (i + 1) "Syntax error."
  | some (r, n) =>
    let j := i + n
    let tok (t : Token) : Except LexError (Option LToken × Nat) := .ok (some ⟨t, src.loc i j⟩, j)
    match r with
    | .white | .newline | .lineComment => .ok (none, j)
    | .blockComment => do
      let k ← comment src i j 1
      .ok (none, k)
    | .fixed _ t => tok t
    | .int => tok (.int (src.text i j))
    | .float => tok (.float (src.text i j))
    | .ident =>
      let s := (cs.extract i j).toList
      match invalidIdentChar s with
      | none => tok (.ident (String.ofList s))
      | some k =>
        src.err (i + k) (i + k + 1) s!"Unexpected character '{String.singleton (s[k]?.getD ' ')}'."
    | .string => do
      let (bytes, k) ← string src j #[]
      .ok (some ⟨.string bytes.toList, src.loc i k⟩, k)
    | .charPlain => tok (.char (cs[i + 1]?.getD ' '))
    | .charEscape =>
      let c := match cs[i + 2]? with
        | some 't' => '\t' | some 'n' => '\n' | some 'r' => '\r'
        | some c => c | none => ' '
      tok (.char c)
    | .charUnicode =>
      match scalarOfHex (cs.extract (i + 4) (j - 2)).toList with
      | some u => tok (.char u)
      | none => src.err i j "Malformed Unicode escape."
    | .charHex =>
      let v := hexVal (cs[i + 3]?.getD '0') * 16 + hexVal (cs[i + 4]?.getD '0')
      if v > 127 then src.err i j "Invalid Unicode character." else tok (.char (Char.ofNat v))
    | .eof => tok .eof
    | .complX => src.err i j s!"Unexpected character '{src.text i j}'."
    | .any => src.err i j "Syntax error."

/-- Run `step` until `eof`. Every step except `eof` consumes at least one scalar, so the
input size plus one bounds the number of steps; `fuel` is that bound. -/
def run (src : LexSource) : Nat → Nat → Array LToken → Except LexError (Array LToken)
  | 0, i, _ => src.err i i "Syntax error."
  | fuel + 1, i, acc => do
    let (t, j) ← step src i
    match t with
    | some lt =>
      if lt.tok == .eof then .ok (acc.push lt) else run src fuel j (acc.push lt)
    | none => run src fuel j acc

end Lex

/-- Lex a whole source: strict UTF-8 decoding, then `token_rec` until end of input. The
result ends with `.eof`. -/
def lex (b : ByteArray) : Except LexError (Array LToken) := do
  let decoded ← decodeUtf8 b
  let src : LexSource := ⟨decoded.map (·.1), decoded.map (·.2), b.size⟩
  Lex.run src (decoded.size + 2) 0 #[]

/-- Lex a Lean string (already valid UTF-8). -/
def lexString (s : String) : Except LexError (Array LToken) := lex s.toUTF8

end Silmaril.Wasm.Wax.Full
