module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue

open Core CoreAdapter GuardBinding.Semantics

structure Site where
  path : Path
  test : Sym
  literal : Int

/-- Read the actual condition occurrence and its binder, not the action
rows. Recheck both typed equality nodes and the specified truth case.
Use only on a reader admitted by `selectSuffix`: load identity, converter
selection and freshness across the entire reader are checked there. -/
def checkedSite (root : Path) (r : Reader) : Option {s : Site // s.literal = r.compare} := do
  let .mk _ (.sseq _ (.mk _ (.sseq _ branch _)) _) := r.source | none
  let .mk _ (.sseq (.mk _ (.base (some cond,.loaded .integer))) (.mk _ (.bound cmp)) tail) := branch | none
  let .mk _ (.sseq (.mk _ (.base (some test,.boolean))) testBody
      (.mk _ (.if_ (.mk _ .boolean (.sym ref)) _ _))) := tail | none
  let (inner, zero, _) ← equality r.integerConverter cmp
  let (_, rhs, _) ← equality r.integerConverter inner
  let some 0 := specifiedInt zero | none
  let k ← specifiedInt rhs
  let _ ← truth cond testBody
  if test.key == ref.key && k == r.compare then
    some ⟨⟨root ++ [0,0,1,1],ref,r.compare⟩,rfl⟩
  else none

@[expose] def site (root : Path) (r : Reader) : Option Site :=
  (checkedSite root r).map Subtype.val

/-- Specified in-range signed operands are fixed by the converter. The
exact equality arms produce 1 or 0; the outer truth case negates the
result of comparing that bit to zero. -/
@[expose] def bit (x y : Int) : Int := if x = y then 1 else 0

@[expose] def normalized (x k : Int) : Bool := !(bit (bit x k) 0 == 1)

/-- From a read operand, not a condition assignment. This rejects
unspecified reads and inputs outside the signed representability lane. -/
@[expose] def Site.value (s : Site) (lo hi : Int) (loaded : Loaded) : Option Bool := do
  let .specified z := loaded | none
  if lo ≤ 0 ∧ 1 ≤ hi ∧ Decision.InRange lo hi z ∧ Decision.InRange lo hi s.literal then
    some (normalized z s.literal)
  else none

/-- The effect-path and Boolean variable occurrence must both match. The
condition symbol is a Core key, not the UID of a translated pure term. -/
def Site.at (s : Site) (b : Bool) (p : Path) : TypedProfile.Pure → Option Bool
  | .mk _ .boolean (.sym ref) => if p == s.path && ref.key == s.test.key then some b else none
  | _ => none

/-- Residual translation evidence at the occurrence interface. The pure
UID is looked up at the condition operand of this effect occurrence;
the effect UID is looked up at the `Eif` itself. This records syntax and
registration, not any valuation or Boolean equality. -/
structure Registration (s : Site) (term : Silmaril.Logic.Smt.SE) where
  pureUID : Path → Option Nat
  effectUID : Path → Option Nat
  expr : Nat → Option Silmaril.Logic.Smt.SE
  cases : Nat → Option (List Silmaril.Logic.Smt.SE)
  pureId : Nat
  effectId : Nat
  pureOccurrence : pureUID s.path = some pureId
  effectOccurrence : effectUID s.path = some effectId
  expression : expr pureId = some term
  guards : cases effectId = some [term,GuardBinding.neg term]

@[expose] def Registration.memoryExpr {s : Site} {term : Silmaril.Logic.Smt.SE}
    (r : Registration s term) := (r.pureUID s.path).bind r.expr

@[expose] def Registration.actionGuards {s : Site} {term : Silmaril.Logic.Smt.SE}
    (r : Registration s term) := (r.effectUID s.path).bind r.cases

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue
