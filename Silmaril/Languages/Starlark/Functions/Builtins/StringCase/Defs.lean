module

public import Init.Data.String.Search
public import Init.Data.String.TakeDrop
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Unicode.Tables
public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (StringCasePredicate)

/-- A zero mask describes a scalar with none of the pinned casing observations. -/
def caseScalarMask (c : Char) : UInt8 :=
  (unicodeCaseRanges.lookup c.toNat).getD 0

def caseMaskIsCased (mask : UInt8) : Bool := mask &&& 1 != 0

def caseMaskStable (upper : Bool) (mask : UInt8) : Bool :=
  mask &&& (if upper then 4 else 2) == 0

inductive TitleScalar where
  | boundary | starter | lowercase | otherUppercase
  deriving DecidableEq, Repr

def caseMaskTitle (mask : UInt8) : TitleScalar :=
  match mask >>> 3 with
  | 1 => .starter
  | 2 => .lowercase
  | 3 => .otherUppercase
  | _ => .boundary

/-- The fold-cased witness and the simple mapping identity tests are separate.
The checked string is valid UTF-8, so equality with its mapped text is
equivalent to stability at each scalar. -/
def stringStableCase (upper : Bool) (text : String) : Bool :=
  text.contains (fun c => caseMaskIsCased (caseScalarMask c)) &&
    text.all (fun c => caseMaskStable upper (caseScalarMask c))

def titleScan (seen previous : Bool) : List Char → Bool
  | [] => seen
  | c :: rest =>
    match caseMaskTitle (caseScalarMask c) with
    | .boundary => titleScan seen false rest
    | .starter => if previous then false else titleScan true true rest
    | .lowercase => if previous then titleScan true true rest else false
    | .otherUppercase => false

def stringCasePredicate (kind : StringCasePredicate) (text : String) : Bool :=
  match kind with
  | .lower => stringStableCase false text
  | .upper => stringStableCase true text
  | .title => titleScan false false text.toList

end Silmaril.Languages.Starlark.Functions.Builtins
