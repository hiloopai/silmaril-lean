module

public import Silmaril.Calculi.ForspLisp.Defs

/-! # Two primitive vocabularies for the same interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp.Profiles

/-- Left-biased union. -/
def extend (p extra : Profile) : Profile := fun x =>
  match p x with
  | some f => some f
  | none => extra x

def boolean (b : Bool) : Datum := if b then .sym "t" else .list []

def lists : Profile
  | "list" => some fun xs => .ok (.list xs)
  | "cons" => some fun
    | [x, .list xs] => .ok (.list (x :: xs))
    | _ => .error "expected a datum and a list"
  | "car" => some fun
    | [.list (x :: _)] => .ok x
    | _ => .error "expected a nonempty list"
  | "cdr" => some fun
    | [.list (_ :: xs)] => .ok (.list xs)
    | _ => .error "expected a nonempty list"
  | "equal?" => some fun
    | [x, y] => .ok (boolean (x == y))
    | _ => .error "expected two data arguments"
  | _ => none

def binary (f : Int → Int → Datum) : List Datum → Except String Datum
  | [.num x, .num y] => .ok (f x y)
  | _ => .error "expected two integers"

def arithmetic : Profile
  | "+" => some (binary fun x y => .num (x + y))
  | "-" => some (binary fun x y => .num (x - y))
  | "*" => some (binary fun x y => .num (x * y))
  | "=" => some (binary fun x y => boolean (x == y))
  | _ => none

def extended : Profile := extend lists arithmetic

end Silmaril.Calculi.ForspLisp.Profiles
