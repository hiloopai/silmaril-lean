module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Scalar types and external monomorphic values in Lem's prover profile -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Scalar
open Core Elaboration

/-- The initial namespace supplies the unqualified heads. Num declares
three further opaque types. Coincident carriers retain distinct identities. -/
abbrev head (path : Key) (name : String) : TypeCtor := ⟨path, name, 0, 0⟩

variable {n d : Nat} {Γ : Ctx n d}

abbrev atom (path : Key) (name : String) : Ty n :=
  .named (head path name) Fin.elim0 (fun _ => .bool)

abbrev unit : Ty n := atom [] "unit"
abbrev bit : Ty n := atom [] "bit"
abbrev char : Ty n := atom [] "char"
abbrev string : Ty n := atom [] "string"
abbrev numeral : Ty n := atom [] "numeral"
abbrev natural : Ty n := atom ["Num"] "natural"
abbrev int : Ty n := atom ["Num"] "int"
abbrev integer : Ty n := atom ["Num"] "integer"

/-- Byte characters and finite byte strings. Both integer types are unbounded
on the HOL and Isabelle targets. Unrelated type constructors keep their meanings. -/
@[instance_reducible] def types (base : TypeModel) : TypeModel where
  interpret c := match c.modulePath, c.name, c.arity, c.numArity with
    | [], "unit", 0, 0 => fun _ _ => ⟨Unit, ()⟩
    | [], "bit", 0, 0 => fun _ _ => ⟨Bool, false⟩
    | [], "char", 0, 0 => fun _ _ => ⟨UInt8, 0⟩
    | [], "string", 0, 0 => fun _ _ => ⟨List UInt8, []⟩
    | [], "numeral", 0, 0 | ["Num"], "natural", 0, 0 => fun _ _ => ⟨Nat, 0⟩
    | ["Num"], "int", 0, 0 | ["Num"], "integer", 0, 0 => fun _ _ => ⟨Int, 0⟩
    | _, _, _, _ => base.interpret c

def heads : List TypeCtor :=
  scalarTypes ++ ["natural", "int", "integer"].map (head ["Num"])

/-- Exactly the type operators on which the scalar model depends. -/
def Realizes (D : TypeModel) : Prop :=
  ∀ c ∈ heads, D.interpret c = (types .unit).interpret c

inductive Number where
  | nat | natural | int | integer
  deriving DecidableEq

def Number.name : Number → String
  | .nat => "nat" | .natural => "natural" | .int => "int" | .integer => "integer"

def Number.ty : Number → Ty n
  | .nat => .nat | .natural => Scalar.natural | .int => Scalar.int | .integer => Scalar.integer

inductive Arithmetic where
  | add | minus | mult
  deriving DecidableEq

def Arithmetic.suffix : Arithmetic → String
  | .add => "Add" | .minus => "Minus" | .mult => "Mult"

def Arithmetic.eval {α : Type} [Add α] [Sub α] [Mul α] : Arithmetic → α → α → α
  | .add => (· + ·) | .minus => (· - ·) | .mult => (· * ·)

inductive Comparison where
  | lt | le | gt | ge
  deriving DecidableEq

def Comparison.suffix : Comparison → String
  | .lt => "Less" | .le => "LessEqual" | .gt => "Greater" | .ge => "GreaterEqual"

def Comparison.eval {α : Type} [LT α] [LE α] [DecidableLT α] [DecidableLE α]
    (c : Comparison) (x y : α) : Bool :=
  match c with
  | .lt => decide (x < y) | .le => decide (x ≤ y)
  | .gt => decide (y < x) | .ge => decide (y ≤ x)

/-- Monomorphic val declarations without a selected Lem body. These names
do not authorize class methods such as (+) or a numeral instance. -/
inductive External where
  | fromNumeral (kind : Number)
  | arithmetic (kind : Number) (op : Arithmetic)
  | comparison (kind : Number) (op : Comparison)
  | intNegate | integerNegate | toCharList | toString | stringLength
  deriving DecidableEq

def externals : List External :=
  [Number.nat, .natural, .int, .integer].flatMap (fun k =>
    [.fromNumeral k] ++ [Arithmetic.add, .minus, .mult].map (.arithmetic k) ++
      [Comparison.lt, .le, .gt, .ge].map (.comparison k)) ++
  [.intNegate, .integerNegate, .toCharList, .toString, .stringLength]

def External.key : External → Key
  | .fromNumeral k => ["Num", k.name ++ "FromNumeral"]
  | .arithmetic k op => ["Num", k.name ++ op.suffix]
  | .comparison k op => ["Num", k.name ++ op.suffix]
  | .intNegate => ["Num", "intNegate"]
  | .integerNegate => ["Num", "integerNegate"]
  | .toCharList => ["String", "toCharList"]
  | .toString => ["String", "toString"]
  | .stringLength => ["String", "stringLength"]

def External.ty : External → Ty n
  | .fromNumeral k => .arr numeral k.ty
  | .arithmetic k _ => .arr k.ty (.arr k.ty k.ty)
  | .comparison k _ => .arr k.ty (.arr k.ty .bool)
  | .intNegate => .arr int int
  | .integerNegate => .arr integer integer
  | .toCharList => .arr string (.list char)
  | .toString => .arr (.list char) string
  | .stringLength => .arr string .nat

abbrev External.scheme (e : External) : Scheme := ⟨0, e.ty⟩

def External.meaning (base : TypeModel) (δ : TyEnv n) :
    (e : External) → @Val n (types base) δ e.ty
  | .fromNumeral .nat | .fromNumeral .natural => id
  | .fromNumeral .int | .fromNumeral .integer => Int.ofNat
  | .arithmetic .nat op | .arithmetic .natural op => op.eval (α := Nat)
  | .arithmetic .int op | .arithmetic .integer op => op.eval (α := Int)
  | .comparison .nat op | .comparison .natural op => op.eval (α := Nat)
  | .comparison .int op | .comparison .integer op => op.eval (α := Int)
  | .intNegate | .integerNegate => Int.neg
  | .toCharList | .toString => id
  | .stringLength => List.length

/-- The prover interpretation of Assert_extra.failwith chooses the distinguished
point of the result type. OCaml raises an exception instead. -/
abbrev failScheme : Scheme := ⟨1, .arr string (.param 0)⟩

inductive Sym : Scheme → Type where
  | failwith : Sym failScheme
  | external (e : External) : Sym e.scheme
  | unit : Sym ⟨0, Scalar.unit⟩
  | bit (b : Bool) : Sym ⟨0, Scalar.bit⟩
  | char (c : UInt8) : Sym ⟨0, Scalar.char⟩
  | charCode : Sym ⟨0, .arr Scalar.char .nat⟩
  | string (bytes : List UInt8) : Sym ⟨0, Scalar.string⟩
  | numeral (k : Nat) : Sym ⟨0, Scalar.numeral⟩

def fragment : Fragment := ⟨Sym⟩

def model (base : TypeModel) : @Model (types base) fragment
  | _, .failwith, δ => fun _ => (δ 0).point
  | _, .external e, δ => e.meaning base δ
  | _, .unit, _ => ()
  | _, .bit b, _ => b
  | _, .char c, _ => c
  | _, .charCode, _ => UInt8.toNat
  | _, .string bytes, _ => bytes
  | _, .numeral k, _ => k

/-- Lookup for an already resolved specification. No unqualified fallback. -/
def lookup (k : Key) (s : Scheme) : Option {e : External // e.key = k ∧ e.scheme = s} := do
  let e ← externals.find? (fun e => e.key == k)
  if h : e.key = k ∧ e.scheme = s then return ⟨e, h⟩ else none

def External.entry (e : External) : Entry fragment := ⟨e.scheme, .external e⟩

theorem Number.subst (k : Number) (args : Fin 0 → Ty n) :
    k.ty.subst args = k.ty := by cases k <;> rfl

theorem External.subst (e : External) (args : Fin 0 → Ty n) :
    e.ty.subst args = e.ty := by
  cases e <;> simp only [ty, Ty.subst, Number.subst] <;> rfl

def External.term (e : External) : Term fragment Γ e.ty :=
  (⟨_, Sym.external e, Fin.elim0⟩ : Ref fragment n).term (e.subst Fin.elim0)

def litUnit : Term fragment Γ unit := .global ⟨_, Sym.unit, Fin.elim0⟩
def litBit (b : Bool) : Term fragment Γ bit := .global ⟨_, Sym.bit b, Fin.elim0⟩
def litChar (c : UInt8) : Term fragment Γ char := .global ⟨_, Sym.char c, Fin.elim0⟩
def charCode : Term fragment Γ (.arr char .nat) := .global ⟨_, Sym.charCode, Fin.elim0⟩
def litString (bs : List UInt8) : Term fragment Γ string := .global ⟨_, Sym.string bs, Fin.elim0⟩
def payload (k : Nat) : Term fragment Γ numeral := .global ⟨_, Sym.numeral k, Fin.elim0⟩

/-- The parser retains the decoded string and numeric character code. Check the
byte bound before narrowing. Numeric expressions still require Num.Numeral. -/
def literal? (Γ : Ctx n d) : Surface.Literal → Option (Inferred fragment Γ)
  | .unit => some ⟨_, litUnit⟩
  | .bool b => some ⟨_, .bool b⟩
  | .bit b => some ⟨_, litBit b⟩
  | .char _ c => if c < 256 then some ⟨_, litChar c.toUInt8⟩ else none
  | .str _ s => some ⟨_, litString s.toUTF8.data.toList⟩
  | .num .. => none

end Silmaril.Logic.Lem.Library.Scalar
