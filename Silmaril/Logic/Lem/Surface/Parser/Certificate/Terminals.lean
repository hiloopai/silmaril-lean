module
public import Silmaril.Logic.Lem.Surface.Parser.Precedence.Defs

/-! # Terminals for the numbered Lem productions

Names of terminals follow ocamlyacc. Infix symbols reuse the precedence
table. An escaped name stays an X regardless of its payload.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser.Certificate

open Lexer

def operatorTag : Precedence.Terminal → String
  | .StarstarX => "StarstarX"
  | .Star => "Star"
  | .StarX => "StarX"
  | .Plus => "Plus"
  | .PlusX => "PlusX"
  | .ColonColon => "ColonColon"
  | .At => "At"
  | .AtX => "AtX"
  | .Eq => "Eq"
  | .EqualX => "EqualX"
  | .GtEq => "GtEq"
  | .GtEqX => "GtEqX"
  | .IN => "IN"
  | .MEM => "MEM"
  | .AmpAmp => "AmpAmp"
  | .BarBar => "BarBar"
  | .MinusMinusGt => "MinusMinusGt"

def fixedTag : String → Option String
  | "as" => some "As"
  | "fun" => some "Fun_"
  | "function" => some "Function_"
  | "with" => some "With"
  | "match" => some "Match"
  | "let" => some "Let_"
  | "and" => some "And"
  | "in" => some "In"
  | "of" => some "Of"
  | "rec" => some "Rec"
  | "type" => some "Type"
  | "module" => some "Module_"
  | "rename" => some "Rename"
  | "struct" => some "Struct"
  | "end" => some "End"
  | "open" => some "Open_"
  | "import" => some "Import_"
  | "include" => some "Include_"
  | "begin" => some "Begin_"
  | "if" => some "If_"
  | "then" => some "Then"
  | "else" => some "Else"
  | "val" => some "Val"
  | "class" => some "Class_"
  | "instance" => some "Inst"
  | "default_instance" => some "Inst_default"
  | "indreln" => some "Indreln"
  | "forall" => some "Forall"
  | "exists" => some "Exists"
  | "inline" => some "Inline"
  | "lem_transform" => some "Lem_transform"
  | "declare" => some "Declare"
  | "infix" => some "Infix"
  | "field" => some "Field"
  | "automatic" => some "Automatic"
  | "manual" => some "Manual"
  | "exhaustive" => some "Exhaustive"
  | "inexhaustive" => some "Inexhaustive"
  | "ascii_rep" => some "AsciiRep"
  | "compile_message" => some "CompileMessage"
  | "set_flag" => some "SetFlag"
  | "termination_argument" => some "TerminationArgument"
  | "pattern_match" => some "PatternMatch"
  | "right_assoc" => some "RightAssoc"
  | "left_assoc" => some "LeftAssoc"
  | "non_assoc" => some "NonAssoc"
  | "non_exec" => some "NonExec"
  | "special" => some "Special"
  | "target_rep" => some "TargetRep"
  | "target_sorts" => some "TargetSorts"
  | "target_type" => some "TargetType"
  | "target_const" => some "TargetConst"
  | "lemma" => some "Lemma"
  | "assert" => some "Assert"
  | "theorem" => some "Theorem"
  | "do" => some "Do"
  | "witness" => some "Witness"
  | "check" => some "Check"
  | "." => some "Dot"
  | "(" => some "Lparen"
  | ")" => some "Rparen"
  | "," => some "Comma"
  | "_" => some "Under"
  | ":" => some "Colon"
  | "~{" => some "NegLcurly"
  | "{" => some "Lcurly"
  | "}" => some "Rcurly"
  | ";" => some "Semi"
  | "[" => some "Lsquare"
  | "]" => some "Rsquare"
  | "|" => some "Bar"
  | "->" => some "Arrow"
  | ";;" => some "SemiSemi"
  | "=>" => some "EqGt"
  | "==>" => some "EqEqGt"
  | "<|" => some "LtBar"
  | "|>" => some "BarGt"
  | "[|" => some "BraceBar"
  | "|]" => some "BarBrace"
  | ".[" => some "DotBrace"
  | "<-" => some "LeftArrow"
  | _ => none

def symbolTag (s : String) : Option String :=
  match Precedence.terminal? s with
  | some op => some (operatorTag op)
  | none => fixedTag s

/-- Classification of an already scanned token. Unit takes two shifts. -/
def tag : Kind → Option String
  | .sym s => symbolTag s
  | .name _ => some "X"
  | .tyvar _ => some "Tyvar"
  | .nvar _ => some "Nvar"
  | .backend _ => some "BacktickString"
  | .literal (.bool b) => some (if b then "True" else "False")
  | .literal (.bit b) => some (if b then "HashOne" else "HashZero")
  | .literal (.str ..) => some "String"
  | .literal (.char ..) => some "Char"
  | .literal .unit => none
  | .literal (.num raw _) =>
    some (match raw.toList with
      | '0' :: 'b' :: _ | '0' :: 'B' :: _ => "BinNum"
      | '0' :: 'o' :: _ | '0' :: 'O' :: _ => "OctNum"
      | '0' :: 'x' :: _ | '0' :: 'X' :: _ => "HexNum"
      | _ => "Num")
  | .eof => some "Eof"

end Silmaril.Logic.Lem.Surface.Parser.Certificate
