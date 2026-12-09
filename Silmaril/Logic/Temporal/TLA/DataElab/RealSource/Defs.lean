module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Thms
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Infinity.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! An opt-in exact-decimal interpretation of the pinned Reals signature.

It extends the integer profile with `Real`, `/` and `Infinity` from the
pinned `Reals` module. `Infinity` is the designated `Value.infinity`, admitted
by its full declaration identity only. Decimal
literals lower to the attested `/` applied to two natural numerals, following
*Specifying Systems* §16.1.11.

The Naturals and Integers identities of `+`, binary `-`, `*` and `-.` take
the ordered-field operations on every real (Figs. 18.6–18.7). `<`, `>`,
`\leq` and `\geq` take the field order on reals extended by the stipulated
`Infinity` arms of Fig. 18.5b against a real; arithmetic on `Infinity` keeps
the integer policy. The Naturals `^` takes integer powers of every nonzero real
base and positive natural powers of zero (Fig. 18.5b); `0 ^ b` for `b ≤ 0`
and non-integral exponents are left to the policy. The Naturals `..` takes
the integers between any two real bounds (Fig. 18.6). `Nat`, `Int`, `%` and
`\div` keep their integer contracts.
-/

namespace Silmaril.Logic.Temporal.TLA.DataElab.RealSource

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy numericSignature)

universe u

@[expose] public section

def realsId : ModuleId := "tlaplus/" ++ IntegerSource.revision ++ "/real-signatures/Reals"

inductive RealPrimitive where
  | reals | div | infinity
  | add | sub | mul | neg | le | lt | ge | gt | pow | interval
  deriving DecidableEq, Repr

def RealPrimitive.arity : RealPrimitive → Nat
  | .reals | .infinity => 0
  | .neg => 1
  | .div | .add | .sub | .mul | .le | .lt | .ge | .gt | .pow | .interval => 2

/-- Reals members in original source unit order, with arity and admitted interpretation. -/
def members : List (Name × Nat × Option RealPrimitive) :=
  [(.ident "Real", 0, some .reals), (.symbol .infix "/", 2, some .div),
    (.ident "Infinity", 0, some .infinity)]

/-- Link `realsId` only to the signature attested against the pinned source. -/
def inputs : Registry :=
  IntegerSource.inputs ++
    [(realsId, .signature "Reals" [("Integers", IntegerSource.integersId)]
      (members.map fun (op, arity, _) => .operator op (List.replicate arity .expression)))]

abbrev Operator := NumericPrimitive ⊕ RealPrimitive

def Operator.arity : Operator → Nat
  | .inl op => op.arity
  | .inr op => op.arity

/-- Route the attested Naturals and Integers ordered-field operators, `^` and
`..` to their real interpretations; the four order operators include the
`Infinity` arms. Every other integer primitive is unchanged. -/
def lift : NumericPrimitive → Operator
  | .add => .inr .add
  | .sub => .inr .sub
  | .mul => .inr .mul
  | .intNeg => .inr .neg
  | .le => .inr .le
  | .lt => .inr .lt
  | .ge => .inr .ge
  | .gt => .inr .gt
  | .pow => .inr .pow
  | .interval => .inr .interval
  | op => .inl op

def operatorAt : BindingId → Option Operator
  | id@(.declared ⟨moduleId, [.member index]⟩) =>
    if moduleId = realsId then do
      let (_, _, op) ← members[index]?
      return .inr (← op)
    else (IntegerSource.operatorAt id).map lift
  | _ => none

def signature : ExternalSignature := fun id => (operatorAt id).map Operator.arity

def divId : BindingId := .declared ⟨realsId, [.member 1]⟩

theorem signature_div : signature divId = some 2 := by decide

def infinityId : BindingId := .declared ⟨realsId, [.member 2]⟩

/-- Numerator and denominator numerals of a well-formed decimal literal. -/
def decimalTerm? (whole : Nat) (digits : List Char) : Option (Term signature) :=
  if Data.Tagged.Decimal.valid digits then
    some (.external divId 2 signature_div
      [.numeral (Data.Tagged.Decimal.numerator whole digits),
        .numeral (Data.Tagged.Decimal.denominator digits)])
  else none

/-- All operands contribute to the result level. -/
def levels (registry : CheckedRegistry) : Levels.ExternalLevels :=
  IntegerSource.levels registry ++
    members.zipIdx.filterMap fun ((_, arity, _), index) =>
      let binding := BindingId.declared ⟨realsId, [.member index]⟩
      if (registry.findBinding binding).isSome then
        some (binding, ⟨.constant, List.replicate arity ⟨.action, true⟩⟩)
      else none

end

private def lowerDecimal (site : Site) (whole : Nat) (digits : String) :
    LowerM (Term signature) :=
  match decimalTerm? whole digits.toList with
  | some term => pure term
  | none => fail site (.unsupported .literal)

/-- Check levels and lower a nullary definition in the same signature registry. -/
public def lowerState (registry : CheckedRegistry) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature) :=
  Endpoints.lowerStateIn registry (levels registry) signature .core maxDepth id
    { decimal := lowerDecimal }

@[expose] public noncomputable def realDivision (policy : Unspecified.{u}) : Primitive Value.{u} 2 where
  apply
    | [a, b] => Value.div policy a b
    | _ => Value.set SetData.empty
  spec args result := ∀ a b : ℝ, args = [Value.real a, Value.real b] → b ≠ 0 →
    result = Value.real (a / b)
  sound := by
    rintro _ _ a b rfl hb
    exact Value.div_real policy a b hb

/-- A binary operation with an equation on every pair of reals. -/
@[expose] public def realBinary (run : Value.{u} → Value.{u} → Value.{u})
    (law : ℝ → ℝ → Value.{u}) (sound : ∀ a b, run (Value.real a) (Value.real b) = law a b) :
    Primitive Value.{u} 2 where
  apply
    | [a, b] => run a b
    | _ => Value.set SetData.empty
  spec args result := ∀ a b : ℝ, args = [Value.real a, Value.real b] → result = law a b
  sound := by
    rintro _ _ a b rfl
    exact sound a b

@[expose] public noncomputable def realNegation (policy : Unspecified.{u}) : Primitive Value.{u} 1 where
  apply
    | [a] => Value.realNeg policy a
    | _ => Value.set SetData.empty
  spec args result := ∀ a : ℝ, args = [Value.real a] → result = Value.real (-a)
  sound := by
    rintro _ _ a rfl
    exact Value.realNeg_real policy a

/-- An order operator: the field order `law` on two reals, a fixed truth value
for a real against `Infinity` (`below`) and for `Infinity` against a real
(`above`), and `self` on `Infinity` against itself (Fig. 18.5b). -/
@[expose] public def extendedOrder (run : Value.{u} → Value.{u} → Value.{u}) (law : ℝ → ℝ → Prop)
    (below above self : Bool) (finite : ∀ a b, run (Value.real a) (Value.real b) = Value.ofProp (law a b))
    (lower : ∀ a, run (Value.real a) Value.infinity = Value.boolean below)
    (upper : ∀ a, run Value.infinity (Value.real a) = Value.boolean above)
    (reflexive : run Value.infinity Value.infinity = Value.boolean self) :
    Primitive Value.{u} 2 where
  apply
    | [a, b] => run a b
    | _ => Value.set SetData.empty
  spec args result :=
    (∀ a b : ℝ, args = [Value.real a, Value.real b] → result = Value.ofProp (law a b)) ∧
    (∀ a : ℝ, args = [Value.real a, Value.infinity] → result = Value.boolean below) ∧
    (∀ a : ℝ, args = [Value.infinity, Value.real a] → result = Value.boolean above) ∧
    (args = [Value.infinity, Value.infinity] → result = Value.boolean self)
  sound := by
    rintro _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a b rfl; exact finite a b
    · rintro a rfl; exact lower a
    · rintro a rfl; exact upper a
    · rintro rfl; exact reflexive

/-- Integer powers of a real base, on the slice `a ≠ 0 ∨ b > 0`. -/
@[expose] public noncomputable def realPower (policy : Unspecified.{u}) : Primitive Value.{u} 2 where
  apply
    | [a, b] => Value.realPow policy a b
    | _ => Value.set SetData.empty
  spec args result := ∀ (a : ℝ) (b : ℤ), args = [Value.real a, Value.integer b] →
    (a ≠ 0 ∨ 0 < b) → result = Value.real (a ^ b)
  sound := by
    rintro _ _ a b rfl h
    exact Value.realPow_real_intCast policy a b h

@[expose] public def constantPrimitive (value : Value.{u}) : Primitive Value.{u} 0 where
  apply := fun _ => value
  spec := fun _ result => result = value
  sound := fun _ _ => rfl

@[expose] public noncomputable def RealPrimitive.interpret (policy : Policy.{u}) :
    (op : RealPrimitive) → Primitive Value.{u} op.arity
  | .reals => constantPrimitive (Value.set SetData.reals)
  | .div => realDivision policy.numeric
  | .infinity => constantPrimitive Value.infinity
  | .add => realBinary (Value.realAdd policy.numeric) (fun a b => Value.real (a + b))
      (Value.realAdd_real policy.numeric)
  | .sub => realBinary (Value.realSub policy.numeric) (fun a b => Value.real (a - b))
      (Value.realSub_real policy.numeric)
  | .mul => realBinary (Value.realMul policy.numeric) (fun a b => Value.real (a * b))
      (Value.realMul_real policy.numeric)
  | .neg => realNegation policy.numeric
  | .le => extendedOrder (Value.extendedLe policy.numeric) (· ≤ ·) true false true
      (Value.extendedLe_real _) (Value.extendedLe_real_infinity _)
      (Value.extendedLe_infinity_real _) (Value.extendedLe_self _ _)
  | .ge => extendedOrder (fun x y => Value.extendedLe policy.numeric y x) (fun a b => b ≤ a)
      false true true (fun a b => Value.extendedLe_real _ b a) (Value.extendedLe_infinity_real _)
      (Value.extendedLe_real_infinity _) (Value.extendedLe_self _ _)
  | .lt => extendedOrder (Value.extendedLt policy.numeric) (· < ·) true false false
      (Value.extendedLt_real _) (Value.extendedLt_real_infinity _)
      (Value.extendedLt_infinity_real _) (Value.extendedLt_self _ _)
  | .gt => extendedOrder (fun x y => Value.extendedLt policy.numeric y x) (fun a b => b < a)
      false true false (fun a b => Value.extendedLt_real _ b a) (Value.extendedLt_infinity_real _)
      (Value.extendedLt_real_infinity _) (Value.extendedLt_self _ _)
  | .pow => realPower policy.numeric
  | .interval => realBinary (Value.realInterval policy.numeric)
      (fun a b => Value.set (SetData.realRange a b)) (Value.realInterval_real policy.numeric)

@[expose] public noncomputable def interpretOperator (policy : Policy.{u}) (arity : Nat) :
    (op : Option Operator) → op.map Operator.arity = some arity → Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some (.inl op), admitted => (Option.some.inj admitted) ▸ policy.primitive op
  | some (.inr op), admitted => (Option.some.inj admitted) ▸ op.interpret policy

@[expose] public noncomputable def external (policy : Policy.{u}) : ExternalInterpretation Value.{u} signature :=
  fun id arity => interpretOperator policy arity (operatorAt id)

end Silmaril.Logic.Temporal.TLA.DataElab.RealSource
