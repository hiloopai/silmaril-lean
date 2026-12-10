module

public import Silmaril.Logic.Lem.Library.Numbers.Words
public import Silmaril.Logic.Lem.Directives.Linker.Declaration

/-! # Foreign syntax used at the numerical printer sites in the pinned Lem library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Printers
open Core Elaboration

/-- Only these forms occur in the selected numerical printers.
Formals are positional and annotations are resolved in source scope. -/
inductive Expr where
  | token (text : String)
  | arg (slot : Nat)
  | one
  | app (f a : Expr)
  | typed (body : Expr) (annotation : Ty 0)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

def read (ns : Namespace) (xs : List String) : Surface.ExprNode → Option Expr
  | .paren e => read ns xs e.val
  | .backend text => some (.token text)
  | .ident ⟨x, []⟩ => (xs.idxOf? x.val).map .arg
  | .lit (.num _ 1) => some .one
  | .app f x => do return .app (← read ns xs f.val) (← read ns xs x.val)
  | .typed e t => do
    let a ← (lowerTypeIn ns [] (t.span.stop.offset - t.span.start.offset + 1) t).toOption
    return .typed (← read ns xs e.val) a.val
  | _ => none

inductive Printer where
  | operator (text : String)
  | body (arity : Nat) (expr : Expr)

def Printer.matches (p : Printer) (ns : Namespace) (xs : List Surface.Name) (rhs : Surface.TermRep) : Bool :=
  match p, rhs with
  | .operator text, .operator .default op => xs.isEmpty && op == text
  | .body n expr, .replacement e =>
    xs.length == n && read ns (xs.map (·.val)) e.val == some expr
  | _, _ => false

def atom (text : String) := Printer.body 0 (.token text)
def call (text : String) (x : Expr := .arg 0) := Expr.app (.token text) x
def both (text : String) := Expr.app (call text) (.arg 1)
def numTy (name : String) : Ty 0 :=
  if name == "nat" then .nat else Scalar.atom ["Num"] name

def word (hol : Bool) (kind : String) : String → Option Printer :=
  let a := numTy kind
  let castWord f := Printer.body 1 (.typed f a)
  let bin f op := if hol then Printer.body 2 (.typed (both f) a) else .operator op
  fun tag => match tag with
  | "FromNumeral" => some (castWord (call (if hol then "n2w" else "word_of_int")))
  | "FromNat" | "FromNatural" =>
    some (castWord (if hol then call "n2w" else call "word_of_int" (call "int")))
  | "Less" => some (if hol then .operator "<" else atom "word_sless")
  | "LessEqual" => some (if hol then .operator "<=" else atom "word_sle")
  | "Greater" => if hol then some (.operator ">") else none
  | "GreaterEqual" => if hol then some (.operator ">=") else none
  | "Negate" => some (if hol then castWord (call "-") else .body 1 (call "-"))
  | "Add" => some (bin "word_add" "+")
  | "Minus" => some (bin "word_sub" "-")
  | "Mult" => some (bin "word_mul" "*")
  | "Div" => some (bin "word_div" "div")
  | "Mod" => some (bin "word_mod" "mod")
  | "Pow" => if hol then none else some (.operator "^")
  | _ => none

def field (hol : Bool) (kind tag : String) : Option Printer :=
  let fract x := Printer.body 1 (.app (call "Fract" x) (.typed .one Scalar.integer))
  match kind, tag with
  | _, "Less" => some (.operator "<")
  | _, "Greater" => some (.operator ">")
  | _, "LessEqual" => some (.operator (if hol then "<=" else "\\<le>"))
  | _, "GreaterEqual" => some (.operator (if hol then ">=" else "\\<ge>"))
  | _, "Add" => some (.operator "+")
  | _, "Minus" => some (.operator "-")
  | _, "Mult" => some (.operator "*")
  | _, "Div" => some (.operator (if hol then "/" else "div"))
  | "rational", "FromNumeral" => some (if hol then .body 1 (.typed (call "") (numTy kind))
      else fract (.typed (call "") Scalar.integer))
  | "rational", "FromInteger" | "rational", "FromInt" =>
    some (if hol then .body 1 (call "rat_of_int") else fract (.arg 0))
  | "rational", "Numerator" | "rational", "Denominator" =>
    some (.body 1 (if hol then call tag else
      call (if tag == "Numerator" then "fst" else "snd") (call "quotient_of")))
  | "real", "FromNumeral" =>
    some (.body 1 (if hol then call "real_of_num" else .typed (call "") (numTy kind)))
  | "real", "FromInteger" => some (.body 1 (call "real_of_int"))
  | "real", "Sqrt" => some (atom "sqrt")
  | "real", "Ceiling" => some (atom (if hol then "clg" else "ceiling"))
  | "real", "Floor" => some (atom (if hol then "flr" else "floor"))
  | _, _ => none

/-- Use lists so that the kernel can replay prefix tests even in a
catalogue with noncomputable values. -/
def splitName (name : String) : Option (String × String) := do
  let kind ← ["natural", "nat", "integer", "int32", "int64", "int", "rational", "real"].find?
    (fun k => k.toList.isPrefixOf name.toList)
  return (kind, String.ofList (name.toList.drop kind.length))

/-- Invoked only at a local key in the current external catalogue. -/
def external (t : Surface.Target) (k : Key) : Option Printer := do
  guard (t matches .hol | .isabelle)
  let hol := t == .hol
  if hol && k.head? == some "Num_extra" then
    match k with
    | [_, "naturalOfString"] => return atom "toNum"
    | [_, "integerDiv_t"] => return atom "$/"
    | [_, "integerRem_t"] | [_, "integerRem_f"] => return atom "$%"
    | _ => none
  let ["Num", name] := k | none
  let (kind, tag) ← splitName name
  match kind with
  | "int32" | "int64" => word hol kind tag
  | "rational" | "real" => field hol kind tag
  | _ =>
    let nat := kind == "nat" || kind == "natural"
    match tag with
    | "Div" => return .operator (if !hol then "div" else if nat then "DIV" else "/")
    | "Mod" => return .operator (if !hol then "mod" else if nat then "MOD" else "%")
    | "Pow" => return .operator (if hol then "**" else "^")
    | "Abs" => return atom (if hol then "ABS" else "abs")
    | "FromNat" | "FromNatural" =>
      if nat then return if hol then .body 1 (.typed (call "") (numTy kind)) else atom ""
      else return atom (if hol then "int_of_num" else "int")
    | "FromInt" | "FromInteger" =>
      if nat then return .body 1 (if hol then call "Num" (call "ABS") else call "nat" (call "abs"))
      else return atom (if hol && kind == "int" then "I" else "")
    | "FromInt32" | "FromInt64" => return atom (if hol then "w2int" else "sint")
    | _ => none

/-- Additional foreign printers for *ordinary* source functions. Use
them only as metadata on a definition already present at this scheme. -/
def ordinary (t : Surface.Target) (k : Key) : Option (Ty 0 × Printer) := do
  guard (t matches .hol | .isabelle)
  let ["Num", name] := k | none
  let (kind, tag) ← splitName name
  let a := numTy kind
  let hol := t == .hol
  let nat := kind == "nat" || kind == "natural"
  let fixed := kind == "int32" || kind == "int64"
  let fld := kind == "rational" || kind == "real"
  match tag with
  | "Succ" => guard nat; return (.arr a a, atom (if hol then "SUC" else "Suc"))
  | "Pred" => guard (nat && hol); return (.arr a a, atom "PRE")
  | "Min" | "Max" =>
    guard (!(fixed && !hol || kind == "rational" && hol))
    let f := if tag == "Min" then "min" else "max"
    let text := if !hol || fld then f else if fixed then "word_s" ++ f
      else if nat then f.toUpper else "int_" ++ f
    return (binary a, atom text)
  | "Abs" => guard (fld && !hol); return (.arr a a, atom "abs")
  | "Negate" => guard (fld && !hol); return (.arr a a, .body 1 (call "-"))
  | "PowNat" =>
    guard (fld && (!hol || kind == "real"))
    return (power a, if hol then .operator "pow" else atom "power")
  | "FromFrac" =>
    guard (kind == "rational")
    return (.arr Scalar.int (.arr Scalar.int a), .body 2 (both (if hol then "rat_cons" else "Fract")))
  | "FromInt" | "FromInteger" =>
    guard (fixed && !hol)
    let src := if tag == "FromInt" then Scalar.int else Scalar.integer
    return (.arr src a, .body 1 (.typed (call "word_of_int") a))
  | "FromInt32" | "FromInt64" =>
    guard (fixed && tag != "FromInt" ++ String.ofList (kind.toList.drop 3))
    let src := if tag == "FromInt32" then FixedTypes.int32 else FixedTypes.int64
    return (.arr src a, .body 1 (.typed (call (if hol then "sw2sw" else "scast")) a))
  | _ => none

/-- These are backend type names, never replacements for a source type.
The two float placeholders remain uninterpreted. -/
def typeToken (t : Surface.Target) (name : String) : Option (String × Option Nat) :=
  match t, name with
  | .hol, "nat" | .hol, "natural" | .hol, "numeral" => some ("num", none)
  | .isabelle, "nat" | .isabelle, "natural" => some ("nat", none)
  | .hol, "int32" => some ("word32", none)
  | .hol, "int64" => some ("word64", none)
  | .isabelle, "int32" => some ("word", some 32)
  | .isabelle, "int64" => some ("word", some 64)
  | .hol, "float32" | .hol, "float64" => some ("XXX", none)
  | .isabelle, "float32" | .isabelle, "float64" => some ("???", none)
  | .hol, "int" | .hol, "integer" | .isabelle, "int" | .isabelle, "integer" => some ("int", none)
  | .hol, "rational" | .isabelle, "rational" => some ("rat", none)
  | .hol, "real" | .isabelle, "real" => some ("real", none)
  | _, _ => none

def typeBody : Surface.TypeNode → Option (String × Option Nat)
  | .backend text [] => some (text, none)
  | .backend text [⟨_, .length ⟨_, .const n⟩⟩] => some (text, some n)
  | _ => none

def sourceType (name : String) : Ty 0 :=
  if name == "numeral" then Scalar.numeral else numTy name

def termSite (x : String) : Publication := {metadata := ["target_rep " ++ x]}
def typeSite (x : String) : Publication := {metadata := ["target_rep type " ++ x]}

end Silmaril.Logic.Lem.Library.Numbers.Printers
