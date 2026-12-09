module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics

open Silmaril.Logic.Smt

/-- Only the datatype constructors used in the transcript are named here.
Other inhabitants of the type-code sorts are opaque and can be distinct. -/
inductive IntegerBase where
  | int | other (index : Nat)
  deriving DecidableEq
inductive IntegerType where
  | bool | signed (base : IntegerBase) | other (index : Nat)
  deriving DecidableEq
inductive BasicType where
  | integer (ty : IntegerType) | other (index : Nat)
  deriving DecidableEq
inductive CType where
  | basic (ty : BasicType) | other (index : Nat)
  deriving DecidableEq
inductive Loaded where
  | specified (value : Int) | unspecified (type : CType)
  deriving DecidableEq

inductive Value where
  | bool (b : Bool) | int (z : Int) | loaded (v : Loaded) | ctype (t : CType)
  | basicType (t : BasicType) | integerType (t : IntegerType) | integerBase (t : IntegerBase)
  deriving DecidableEq

/-- Typed assignments and arbitrary *fixed* interpretations for `get_Int` on
an unspecified constructor and for integer modulo at a zero divisor. -/
structure Valuation where
  bool : String → Bool
  int : String → Int
  loaded : String → Loaded
  ctype : String → CType
  basicType : String → BasicType
  integerType : String → IntegerType
  integerBase : String → IntegerBase
  getUnspecifiedInt : CType → Int
  modZero : Int → Int

def Valuation.constant (v : Valuation) (n : String) : TermSort → Value
  | .bool => .bool (v.bool n)
  | .int => .int (v.int n)
  | .loadedInt => .loaded (v.loaded n)
  | .ctype => .ctype (v.ctype n)
  | .basicType => .basicType (v.basicType n)
  | .integerType => .integerType (v.integerType n)
  | .integerBase => .integerBase (v.integerBase n)

def Value.asBool : Value → Option Bool
  | .bool b => some b
  | _ => none

def Value.asInt : Value → Option Int
  | .int z => some z
  | _ => none

@[simp] def Loaded.field (off : CType → Int) : Loaded → Int
  | .specified z => z
  | .unspecified t => off t

def Valuation.field (v : Valuation) : Loaded → Int := Loaded.field v.getUnspecifiedInt

def Loaded.isSpecified : Loaded → Bool
  | .specified _ => true
  | .unspecified _ => false

def evalCtor : String → TermSort → List Value → Option Value
  | "h62617369635f7479", .ctype, [.basicType t] => some (.ctype (.basic t))
  | "h626f6f6c5f697479", .integerType, [] => some (.integerType .bool)
  | "h696e745f69627479", .integerBase, [] => some (.integerBase .int)
  | "h696e74656765725f627479", .basicType, [.integerType t] => some (.basicType (.integer t))
  | "h7369676e65645f697479", .integerType, [.integerBase t] => some (.integerType (.signed t))
  | "h7370656369666965645f496e74", .loadedInt, [.int z] => some (.loaded (.specified z))
  | "h756e7370656369666965645f496e74", .loadedInt, [.ctype t] => some (.loaded (.unspecified t))
  | _, _, _ => none

/-- The finite v1 syntax, without solver calls or a convention for failed
accessors. Integer `%` is Euclidean remainder for nonzero divisors. -/
def eval (v : Valuation) : Nat → SE → Option Value
  | 0, _ => none
  | _+1, .atom "true" => some (.bool true)
  | _+1, .atom "false" => some (.bool false)
  | _+1, .list [.atom "numeral", .atom n] => Value.int <$> n.toInt?
  | _+1, .list [.atom "const", .atom n, t] => v.constant n <$> parseSort t
  | fuel+1, .list (.atom op :: args) => do
    let sub := eval v fuel
    match op, args with
    | "ctor", .atom n :: t :: xs => evalCtor n (← parseSort t) (← xs.mapM sub)
    | "field", [.atom "h6765745f496e74", .atom "int", x] => do
      let .loaded l ← sub x | none
      return .int (v.field l)
    | "is", [.atom n, x] => do
      let .loaded l ← sub x | none
      if n == "h7370656369666965645f496e74" then return .bool l.isSpecified
      else if n == "h756e7370656369666965645f496e74" then return .bool (!l.isSpecified)
      else none
    | "ite", [c,t,e] => if (← (← sub c).asBool) then sub t else sub e
    | "eq", [a,b] => return .bool (decide ((← sub a) = (← sub b)))
    | "not", [a] => return .bool (!(← (← sub a).asBool))
    | "and", _ => return .bool ((← args.mapM fun a => (sub a).bind Value.asBool).all id)
    | "or", _ => return .bool ((← args.mapM fun a => (sub a).bind Value.asBool).any id)
    | "xor", [a,b] => return .bool ((← (← sub a).asBool) != (← (← sub b).asBool))
    | "implies", [a,b] => return .bool (!(← (← sub a).asBool) || (← (← sub b).asBool))
    | "le", [a,b] => return .bool (decide ((← (← sub a).asInt) ≤ (← (← sub b).asInt)))
    | "add", _ :: _ :: _ => return .int ((← args.mapM fun a => (sub a).bind Value.asInt).foldl (· + ·) 0)
    | "mul", _ :: _ :: _ => return .int ((← args.mapM fun a => (sub a).bind Value.asInt).foldl (· * ·) 1)
    | "sub", [a,b] => return .int ((← (← sub a).asInt) - (← (← sub b).asInt))
    | "mod", [a,b] =>
      let x ← (← sub a).asInt
      let y ← (← sub b).asInt
      return .int (if y = 0 then v.modZero x else x % y)
    | _, _ => none
  | _+1, _ => none

def observe (v : Valuation) (e : SE) : Option Value := eval v 64 e

def Holds (v : Valuation) (g : Capture) : Prop :=
  observe v g.decision.queued = some (.bool true) ∧
  ∀ c ∈ g.support, observe v c.queued = some (.bool true)

def checkHolds (v : Valuation) (g : Capture) : Bool :=
  let holds := fun (c : Clause) => decide (observe v c.queued = some (.bool true))
  holds g.decision && g.support.all holds

theorem holds_iff_check (v : Valuation) (g : Capture) : Holds v g ↔ checkHolds v g = true := by
  simp [Holds, checkHolds, List.all_eq_true]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics
