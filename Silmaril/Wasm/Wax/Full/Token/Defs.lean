module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

@[expose] public section

/-! # Wax tokens (full layer)

The terminals of `src/lib-wax/parser.mly` at Wax `v0.3.0`
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), one constructor per `%token`, in
declaration order. The lexer (`Silmaril.Wasm.Wax.Full.Lex`) produces them and the parser
(`Silmaril.Wasm.Wax.Full.Parse`) consumes them. Constructor names are the upstream token names
in lower camel case, with a trailing `_` where the name is a Lean keyword.
-/

namespace Silmaril.Wasm.Wax.Full

/-- A token of `parser.mly`. -/
inductive Token where
  /-- `IDENT`: an identifier that is not a keyword (already checked against `XID`). -/
  | ident (name : String)
  /-- `INT`: the literal's source text. -/
  | int (text : String)
  /-- `FLOAT`: the literal's source text. -/
  | float (text : String)
  /-- `STRING`: the decoded bytes of a string literal. -/
  | string (bytes : List UInt8)
  /-- `CHAR`: one Unicode scalar value. -/
  | char (c : Char)
  /-- `EOF` -/
  | eof
  /-- `;` -/
  | semi
  /-- `#` -/
  | sharp
  /-- `?` -/
  | questionmark
  /-- `(` -/
  | lparen
  /-- `)` -/
  | rparen
  /-- `{` -/
  | lbrace
  /-- `}` -/
  | rbrace
  /-- `[` -/
  | lbracket
  /-- `]` -/
  | rbracket
  /-- `,` -/
  | comma
  /-- `:` -/
  | colon
  /-- `::` -/
  | coloncolon
  /-- `->` -/
  | arrow
  /-- `=>` -/
  | fatarrow
  /-- `=` -/
  | equal
  /-- `:=` -/
  | colonequal
  /-- `@` -/
  | at_
  /-- `'` -/
  | quote
  /-- `.` -/
  | dot
  /-- `..` -/
  | dotdot
  /-- `!` -/
  | bang
  /-- `+` -/
  | plus
  /-- `++` -/
  | plusplus
  /-- `+=` -/
  | plusequal
  /-- `-` -/
  | minus
  /-- `-=` -/
  | minusequal
  /-- `*` -/
  | star
  /-- `*=` -/
  | starequal
  /-- `/` -/
  | slash
  /-- `/=` -/
  | slashequal
  /-- `/s` -/
  | slashs
  /-- `/s=` -/
  | slashsequal
  /-- `/u` -/
  | slashu
  /-- `/u=` -/
  | slashuequal
  /-- `%s` -/
  | percents
  /-- `%s=` -/
  | percentsequal
  /-- `%u` -/
  | percentu
  /-- `%u=` -/
  | percentuequal
  /-- `&` -/
  | ampersand
  /-- `&=` -/
  | ampersandequal
  /-- `|` -/
  | pipe
  /-- `|=` -/
  | pipeequal
  /-- `^` -/
  | caret
  /-- `^=` -/
  | caretequal
  /-- `<<` -/
  | shl
  /-- `<<=` -/
  | shlequal
  /-- `>>s` -/
  | shrs
  /-- `>>s=` -/
  | shrsequal
  /-- `>>u` -/
  | shru
  /-- `>>u=` -/
  | shruequal
  /-- `==` -/
  | equalequal
  /-- `!=` -/
  | bangequal
  /-- `>` -/
  | gt
  /-- `>s` -/
  | gts
  /-- `>u` -/
  | gtu
  /-- `<` -/
  | lt
  /-- `<s` -/
  | lts
  /-- `<u` -/
  | ltu
  /-- `>=` -/
  | ge
  /-- `>=s` -/
  | ges
  /-- `>=u` -/
  | geu
  /-- `<=` -/
  | le
  /-- `<=s` -/
  | les
  /-- `<=u` -/
  | leu
  /-- `_` -/
  | underscore
  /-- `inf` -/
  | inf
  /-- `nan` -/
  | nan
  /-- `fn` -/
  | fn
  /-- `tag` -/
  | tag
  /-- `mut` -/
  | mut_
  /-- `type` -/
  | type_
  /-- `rec` -/
  | rec_
  /-- `open` -/
  | open_
  /-- `nop` -/
  | nop
  /-- `unreachable` -/
  | unreachable
  /-- `null` -/
  | null_
  /-- `do` -/
  | do_
  /-- `while` -/
  | while_
  /-- `loop` -/
  | loop
  /-- `if` -/
  | if_
  /-- `else` -/
  | else_
  /-- `const` -/
  | const
  /-- `let` -/
  | let_
  /-- `as` -/
  | as
  /-- `is` -/
  | is
  /-- `become` -/
  | become
  /-- `br` -/
  | br
  /-- `br_if` -/
  | brIf
  /-- `br_table` -/
  | brTable
  /-- `return` -/
  | return_
  /-- `throw` -/
  | throw
  /-- `throw_ref` -/
  | throwRef
  /-- `br_on_cast` -/
  | brOnCast
  /-- `br_on_cast_fail` -/
  | brOnCastFail
  /-- `br_on_null` -/
  | brOnNull
  /-- `br_on_non_null` -/
  | brOnNonNull
  /-- `try` -/
  | try_
  /-- `try_legacy` -/
  | tryLegacy
  /-- `catch` -/
  | catch_
  /-- `cont` -/
  | cont
  /-- `suspend` -/
  | suspend
  /-- `on` -/
  | on_
  /-- `dispatch` -/
  | dispatch
  /-- `match` -/
  | match_
  /-- `memory` -/
  | memory
  /-- `data` -/
  | data
  /-- `table` -/
  | table
  /-- `elem` -/
  | elem
  /-- `pagesize` -/
  | pagesize
  /-- `shared` -/
  | shared
  /-- `descriptor` -/
  | descriptor
  /-- `describes` -/
  | describes
  /-- `import` -/
  | import_
  deriving DecidableEq, Repr, Inhabited

/-- The fixed spelling of each punctuation and keyword token; `none` for the tokens that
carry a value and for `eof`. -/
def Token.spelling? : Token → Option String
  | .semi => some ";"
  | .sharp => some "#"
  | .questionmark => some "?"
  | .lparen => some "("
  | .rparen => some ")"
  | .lbrace => some "{"
  | .rbrace => some "}"
  | .lbracket => some "["
  | .rbracket => some "]"
  | .comma => some ","
  | .colon => some ":"
  | .coloncolon => some "::"
  | .arrow => some "->"
  | .fatarrow => some "=>"
  | .equal => some "="
  | .colonequal => some ":="
  | .at_ => some "@"
  | .quote => some "'"
  | .dot => some "."
  | .dotdot => some ".."
  | .bang => some "!"
  | .plus => some "+"
  | .plusplus => some "++"
  | .plusequal => some "+="
  | .minus => some "-"
  | .minusequal => some "-="
  | .star => some "*"
  | .starequal => some "*="
  | .slash => some "/"
  | .slashequal => some "/="
  | .slashs => some "/s"
  | .slashsequal => some "/s="
  | .slashu => some "/u"
  | .slashuequal => some "/u="
  | .percents => some "%s"
  | .percentsequal => some "%s="
  | .percentu => some "%u"
  | .percentuequal => some "%u="
  | .ampersand => some "&"
  | .ampersandequal => some "&="
  | .pipe => some "|"
  | .pipeequal => some "|="
  | .caret => some "^"
  | .caretequal => some "^="
  | .shl => some "<<"
  | .shlequal => some "<<="
  | .shrs => some ">>s"
  | .shrsequal => some ">>s="
  | .shru => some ">>u"
  | .shruequal => some ">>u="
  | .equalequal => some "=="
  | .bangequal => some "!="
  | .gt => some ">"
  | .gts => some ">s"
  | .gtu => some ">u"
  | .lt => some "<"
  | .lts => some "<s"
  | .ltu => some "<u"
  | .ge => some ">="
  | .ges => some ">=s"
  | .geu => some ">=u"
  | .le => some "<="
  | .les => some "<=s"
  | .leu => some "<=u"
  | .underscore => some "_"
  | .inf => some "inf"
  | .nan => some "nan"
  | .fn => some "fn"
  | .tag => some "tag"
  | .mut_ => some "mut"
  | .type_ => some "type"
  | .rec_ => some "rec"
  | .open_ => some "open"
  | .nop => some "nop"
  | .unreachable => some "unreachable"
  | .null_ => some "null"
  | .do_ => some "do"
  | .while_ => some "while"
  | .loop => some "loop"
  | .if_ => some "if"
  | .else_ => some "else"
  | .const => some "const"
  | .let_ => some "let"
  | .as => some "as"
  | .is => some "is"
  | .become => some "become"
  | .br => some "br"
  | .brIf => some "br_if"
  | .brTable => some "br_table"
  | .return_ => some "return"
  | .throw => some "throw"
  | .throwRef => some "throw_ref"
  | .brOnCast => some "br_on_cast"
  | .brOnCastFail => some "br_on_cast_fail"
  | .brOnNull => some "br_on_null"
  | .brOnNonNull => some "br_on_non_null"
  | .try_ => some "try"
  | .tryLegacy => some "try_legacy"
  | .catch_ => some "catch"
  | .cont => some "cont"
  | .suspend => some "suspend"
  | .on_ => some "on"
  | .dispatch => some "dispatch"
  | .match_ => some "match"
  | .memory => some "memory"
  | .data => some "data"
  | .table => some "table"
  | .elem => some "elem"
  | .pagesize => some "pagesize"
  | .shared => some "shared"
  | .descriptor => some "descriptor"
  | .describes => some "describes"
  | .import_ => some "import"
  | _ => none

/-- A token with its source span (byte offsets). -/
structure LToken where
  tok : Token
  loc : Loc
  deriving DecidableEq, Repr, Inhabited

end Silmaril.Wasm.Wax.Full
