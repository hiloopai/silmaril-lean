module

public import Silmaril.Logic.Lem.Library.Word.Symbols

/-! # Selected source templates, including explicit operand permutations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

/-- A small recognizer for the templates actually used here. It does not
evaluate arbitrary foreign syntax or install constants. -/
inductive Template where
  | direct (head : String)
  | infixOp (head : String)
  | applied (params : List String) (head : String) (args : List String)
  | unsignedShift (head : String)
  | wordNumeral
  | size (head witness : String)
  deriving DecidableEq, Repr

def BitOp.template (hol fixedWidth : Bool) : BitOp → Template
  | .neg =>
    if hol && !fixedWidth then .direct "words$word_1comp"
    else .applied ["w"] (if hol then "~" else "NOT") ["w"]
  | .logic op =>
    let (h, i) := match op with
      | .land => ("word_and", "AND") | .lor => ("word_or", "OR") | .lxor => ("word_xor", "XOR")
    if hol then .direct (if fixedWidth then h else "words$" ++ h) else .infixOp i
  | .shift op =>
    let (h, i) := match op with
      | .left => ("word_lsl", "<<") | .right => ("word_lsr", ">>") | .arithmetic => ("word_asr", ">>>")
    if hol then .direct (if fixedWidth then h else "words$" ++ h) else .infixOp i

def Symbol.template (t : Surface.Target) (s : Symbol) : Template :=
  let hol := t == .hol
  let direct (h i : String) := Template.direct (if hol then h else i)
  let binary (h i : String) := if hol then Template.direct ("words$" ++ h) else Template.infixOp i
  match s with
  | .sized .fromNatural => .direct "words$n2w"
  | .sized .fromNumeral => if hol then .wordNumeral else .applied ["n"] "" ["n"]
  | .sized .fromBitlist => direct "bitstring$v2w" "of_bl"
  | .sized .zeroExtend => direct "words$w2w" "Word.ucast"
  | .sized .signExtend => direct "words$sw2sw" "Word.scast"
  | .compat32 .neg => .direct "bitNOT"
  | .compat32 (.logic .land) => .direct "bitAND"
  | .compat32 (.logic .lor) => .direct "bitOR"
  | .compat32 (.logic .lxor) => .direct "bitXOR"
  | .compat32 (.shift .left) => .unsignedShift "<<"
  | .compat32 (.shift .right) => .unsignedShift ">>"
  | .compat32 (.shift .arithmetic) => .unsignedShift ">>>"
  | .int32 o | .int64 o => o.template hol true
  | .bits o => o.template hol false
  | .arithmetic .plus => binary "word_add" "+"
  | .arithmetic .minus => binary "word_sub" "-"
  | .arithmetic .times => binary "word_mul" "*"
  | .arithmetic .unsignedDivide => binary "word_div" "div"
  | .arithmetic .signedDivide => binary "word_quot" "sdiv"
  | .arithmetic .modulo => binary "word_mod" "mod"
  | .compare .signedLess => direct "words$word_lt" "Word.word_sless"
  | .compare .signedLessEq => direct "words$word_le" "Word.word_sle"
  | .compare .unsignedLess => binary "word_lo" "<"
  | .compare .unsignedLessEq => binary "word_ls" "\\<le>"
  | .nativeSize => if hol then .size "dimindex" "the_value" else .size "len_of" "TYPE(_)"
  | .theValue => direct "the_value" "TYPE(_)"
  | .length => direct "words$word_len" "size"
  | .signed => direct "integer_word$w2i" "Word.sint"
  | .unsigned => direct "lem$w2ui" "Word.uint"
  | .fromInt => direct "integer_word$i2w" "Word.word_of_int"
  | .natural => direct "words$w2n" "Word.unat"
  | .toHex => .direct "words$word_to_hex_string"
  | .bitlist => direct "bitstring$w2v" "to_bl"
  | .concat => direct "words$word_concat" "Word.word_cat"
  | .extract =>
    if hol then .applied ["lo","hi","v"] "words$word_extract" ["hi","lo","v"]
    else .applied ["lo","hi","v"] "Word.slice" ["lo","v"]
  | .update =>
    if hol then .applied ["v","lo","hi","w"] "words$bit_field_insert" ["hi","lo","w","v"]
    else .applied ["v","lo","hi","w"] "Lem.word_update" ["v","lo","hi","w"]
  | .setBit => if hol then .applied ["w","i","b"] "$:+" ["i","b","w"] else .direct "set_bit"
  | .getBit => if hol then .applied ["w","b"] "words$word_bit" ["b","w"] else .direct "bit"
  | .msb => direct "words$word_msb" "Most_significant_bit.msb"
  | .lsb => direct "words$word_lsb" "Least_significant_bit.lsb"
  | .rotateRight => if hol then .applied ["i","w"] "words$word_ror" ["w","i"] else .direct "Word.word_rotr"
  | .rotateLeft => if hol then .applied ["i","w"] "words$word_rol" ["w","i"] else .direct "Word.word_rotl"
  | .uminus => if hol then .direct "words$word_2comp" else .applied ["w"] "-" ["w"]

def Template.spine : Surface.ExprNode → List String → Option (String × List String)
  | .backend h, xs => some (h, xs)
  | .paren e, xs => spine e.val xs
  | .app f ⟨_, .ident ⟨x, []⟩⟩, xs => spine f.val (x.val :: xs)
  | _, _ => none

def Template.read (xs : List Surface.Name) (r : Surface.TermRep) : Option Template :=
  match xs, r with
  | [⟨_, "n"⟩], .special "%ew" [⟨_, .ident ⟨⟨_, "n"⟩, []⟩⟩] => some .wordNumeral
  | [], .operator .default h => some (.infixOp h)
  | [], .replacement ⟨_, .backend h⟩ => some (.direct h)
  | [], .replacement ⟨_, .app ⟨_, .backend h⟩
      ⟨_, .typed ⟨_, .backend w⟩ ⟨_, .backend "itself" [⟨_, .var "a"⟩]⟩⟩⟩ => some (.size h w)
  | [x, y], .replacement ⟨_, .app ⟨_, .app left ⟨_, .backend h⟩⟩ right⟩ => do
    guard (x.val != y.val && spine left.val [] == some ("", [x.val]) &&
      spine right.val [] == some ("unat", [y.val]))
    return .unsignedShift h
  | _, .replacement e => (spine e.val []).map fun (h, args) => .applied (xs.map (·.val)) h args
  | _, _ => none

def theoryImports : Surface.Target → Elaboration.Key → Option (List String)
  | .hol, ["Machine_word"] => some ["wordsTheory", "wordsLib", "bitstringTheory", "integer_wordTheory"]
  | .isabelle, ["Machine_word"] => some ["Lem", "HOL-Library.Word", "Word_Lib.Generic_set_bit",
      "Word_Lib.Reversed_Bit_Lists", "Word_Lib.Signed_Division_Word"]
  | .hol, ["Word"] => some ["wordsTheory", "wordsLib"]
  | .isabelle, ["Word"] => some ["HOL-Library.Word"]
  | _, _ => none

end Silmaril.Logic.Lem.Library.Word
