module

public import Silmaril.Logic.Milawa.Defs
public import Silmaril.Logic.ACL2.Ordinals.Defs
import Silmaril.Logic.ACL2.Ordinals.Thms

public section

namespace Silmaril.Milawa.Proofs

open Silmaril.Logic.ACL2.Ordinals

/-- Natural atoms and pairs retain their shape. Symbols have the same ORD behavior
as ACL2's non-natural atoms on the domain of recognized ordinal values. -/
def ordinalEncoding : Object → Encoding
  | .nat n => .natural n
  | .symbol _ => .otherAtom
  | .cons head tail => .cons (ordinalEncoding head) (ordinalEncoding tail)

private def ordinalObject : Encoding → Object
  | .natural n => .nat n
  | .otherAtom => .nil
  | .cons head tail => .cons (ordinalObject head) (ordinalObject tail)

private theorem encoding_roundTrip (x : Object) (valid : (ordinalEncoding x).oP = true) :
    ordinalObject (ordinalEncoding x) = x := by
  match x with
  | .nat _ => rfl
  | .cons (.cons e (.nat (c + 1))) r =>
    simp only [ordinalEncoding, Encoding.oP, Bool.and_eq_true] at valid
    simp only [ordinalEncoding, ordinalObject, Object.cons.injEq, and_true]
    exact ⟨encoding_roundTrip e valid.1.1.1, encoding_roundTrip r valid.1.2⟩
  | .symbol _ | .cons (.nat _) _ | .cons (.symbol _) _ |
    .cons (.cons _ (.nat 0)) _ | .cons (.cons _ (.symbol _)) _ |
    .cons (.cons _ (.cons _ _)) _ =>
    simp [ordinalEncoding, Encoding.oP] at valid

private theorem same_encoding {x y : Object}
    (hx : (ordinalEncoding x).oP = true) (hy : (ordinalEncoding y).oP = true) :
    ordinalEncoding x = ordinalEncoding y ↔ x = y := by
  constructor
  · intro equal
    simpa only [encoding_roundTrip x hx, encoding_roundTrip y hy] using congrArg ordinalObject equal
  · exact congrArg ordinalEncoding

theorem ordLess_of_valid (x y : Object) (hx : (ordinalEncoding x).oP = true)
    (hy : (ordinalEncoding y).oP = true) :
    x.ordLess y = (ordinalEncoding x).oLt (ordinalEncoding y) := by
  match x, y with
  | .nat m, .nat n =>
    apply Bool.eq_iff_iff.mpr
    simp only [Object.ordLess, Object.nfix, ordinalEncoding, Encoding.oLt, Encoding.cmp,
      beq_iff_eq, Nat.compare_eq_lt]
    exact decide_eq_true_iff
  | .nat _, .cons (.cons _ (.nat (_ + 1))) _ |
    .cons (.cons _ (.nat (_ + 1))) _, .nat _ => simp [Object.ordLess, ordinalEncoding, Encoding.oLt, Encoding.cmp]
  | .cons (.cons e (.nat (c + 1))) r, .cons (.cons e' (.nat (c' + 1))) r' =>
    simp only [ordinalEncoding, Encoding.oP, Bool.and_eq_true] at hx hy
    have he : (ordinalEncoding e).oP = true := hx.1.1.1
    have he' : (ordinalEncoding e').oP = true := hy.1.1.1
    have hr : (ordinalEncoding r).oP = true := hx.1.2
    have hr' : (ordinalEncoding r').oP = true := hy.1.2
    apply Bool.eq_iff_iff.mpr
    have cmp := Encoding.oLt_makeOrd_iff (⟨ordinalEncoding e, he⟩ : ValidOrdinal)
      (⟨ordinalEncoding e', he'⟩ : ValidOrdinal) (c + 1) (c' + 1) (ordinalEncoding r)
      (ordinalEncoding r')
    change (Object.cons (.cons e (.nat (c + 1))) r).ordLess
      (.cons (.cons e' (.nat (c' + 1))) r') = true ↔ _
    rw [show ordinalEncoding (.cons (.cons e (.nat (c + 1))) r) =
        Encoding.makeOrd (ordinalEncoding e) (c + 1) (ordinalEncoding r) from rfl,
      show ordinalEncoding (.cons (.cons e' (.nat (c' + 1))) r') =
        Encoding.makeOrd (ordinalEncoding e') (c' + 1) (ordinalEncoding r') from rfl, cmp]
    simp only [ValidOrdinal.lt, Object.ordLess, Object.car, Object.cdr, Object.nfix,
      same_encoding he he']
    by_cases ee : e = e'
    · subst e'
      have self : (ordinalEncoding e).oLt (ordinalEncoding e) = false := by
        have no := (WellFounded.irrefl ValidOrdinal.wellFounded).irrefl
          (⟨ordinalEncoding e, he⟩ : ValidOrdinal)
        cases h : (ordinalEncoding e).oLt (ordinalEncoding e) <;> simp_all [ValidOrdinal.lt]
      by_cases cc : c = c'
      · simp [cc, self, ordLess_of_valid r r' hr hr']
      · simp [cc, self]
    · simp [ee, ordLess_of_valid e e' he he']
  | .symbol _, _ | .cons (.symbol _) _, _ | .cons (.nat _) _, _ |
    .cons (.cons _ (.symbol _)) _, _ | .cons (.cons _ (.nat 0)) _, _ |
    .cons (.cons _ (.cons _ _)) _, _ =>
    simp [ordinalEncoding, Encoding.oP] at hx
  | _, .symbol _ | _, .cons (.symbol _) _ | _, .cons (.nat _) _ |
    _, .cons (.cons _ (.symbol _)) _ | _, .cons (.cons _ (.nat 0)) _ |
    _, .cons (.cons _ (.cons _ _)) _ =>
    simp [ordinalEncoding, Encoding.oP] at hy
termination_by sizeOf x
decreasing_by
  all_goals simp_wf
  omega

private theorem remainder_order (e r : Object) (he : (ordinalEncoding e).oP = true)
    (hn : e ≠ .nat 0) (hr : (ordinalEncoding r).oP = true) :
    (!r.isCons || r.car.car.ordLess e) = (ordinalEncoding r).firstExpt.oLt (ordinalEncoding e) := by
  match r with
  | .nat _ =>
    cases e with
    | symbol => simp [ordinalEncoding, Encoding.oP] at he
    | nat n =>
      have npos : 0 < n := Nat.pos_of_ne_zero (fun hz => hn (congrArg Object.nat hz))
      simp [Object.isCons, ordinalEncoding, Encoding.firstExpt, Encoding.oLt, Encoding.cmp,
        Nat.compare_eq_lt, npos]
    | cons head tail =>
      cases head with
      | nat | symbol => simp [ordinalEncoding, Encoding.oP] at he
      | cons exponent coeff =>
        cases coeff with
        | cons | symbol => simp [ordinalEncoding, Encoding.oP] at he
        | nat n => cases n <;> rfl
  | .cons (.cons head (.nat (_ + 1))) _ =>
    simp only [ordinalEncoding, Encoding.oP, Bool.and_eq_true] at hr
    simpa only [Object.isCons, Bool.not_true, Bool.false_or, Object.car, ordinalEncoding,
      Encoding.firstExpt] using ordLess_of_valid head e hr.1.1.1 he
  | .symbol _ | .cons (.nat _) _ | .cons (.symbol _) _ |
    .cons (.cons _ (.nat 0)) _ | .cons (.cons _ (.symbol _)) _ |
    .cons (.cons _ (.cons _ _)) _ =>
    simp [ordinalEncoding, Encoding.oP] at hr

theorem ordp_eq (x : Object) : x.ordp = (ordinalEncoding x).oP := by
  match x with
  | .cons (.cons e (.nat (c + 1))) r =>
    simp only [Object.ordp, Object.nfix, Nat.zero_lt_succ, decide_true, Bool.and_true,
      ordinalEncoding, Encoding.oP, ordp_eq e, ordp_eq r]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨⟨⟨he, hn⟩, hr⟩, h⟩
      exact ⟨⟨⟨he, fun hz => hn ((same_encoding he (y := .nat 0) rfl).mp hz)⟩, hr⟩,
        (remainder_order e r he hn hr) ▸ h⟩
    · rintro ⟨⟨⟨he, hn⟩, hr⟩, h⟩
      have nonzero : e ≠ .nat 0 := fun hz => hn (congrArg ordinalEncoding hz)
      exact ⟨⟨⟨he, nonzero⟩, hr⟩, (remainder_order e r he nonzero hr).symm ▸ h⟩
  | .nat _ | .symbol _ | .cons (.nat _) _ | .cons (.symbol _) _ |
    .cons (.cons _ (.nat 0)) _ | .cons (.cons _ (.symbol _)) _ |
    .cons (.cons _ (.cons _ _)) _ =>
    simp [Object.ordp, Object.nfix, ordinalEncoding, Encoding.oP]

private theorem ofBool_eq_trueSymbol (b : Bool) : Object.ofBool b = .symbol "T" ↔ b = true := by
  cases b <;> decide

theorem ordinalCompatible_wellFounded {interpret : Interpretation}
    (compatible : interpret.OrdinalCompatible) : WellFounded interpret.ordinalLt := by
  let toOrdinal (x : interpret.OrdinalValues) : ValidOrdinal := ⟨ordinalEncoding x.val, by
    have recognized := x.property
    rw [compatible.1, ofBool_eq_trueSymbol, ordp_eq] at recognized
    exact recognized⟩
  apply Subrelation.wf _ (InvImage.wf toOrdinal ValidOrdinal.wellFounded)
  intro x y smaller
  change (toOrdinal x).lt (toOrdinal y)
  change (ordinalEncoding x.val).oLt (ordinalEncoding y.val) = true
  change interpret "ORD<" [x.val, y.val] = .symbol "T" at smaller
  rw [compatible.2, ofBool_eq_trueSymbol,
    ordLess_of_valid _ _ (toOrdinal x).property (toOrdinal y).property] at smaller
  exact smaller

theorem ordinalInterpretation_compatible (fallback : Interpretation) :
    (ordinalInterpretation fallback).OrdinalCompatible :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem ordinalInterpretation_preservesBase {fallback : Interpretation}
    (compatible : fallback.BaseCompatible) : (ordinalInterpretation fallback).BaseCompatible := by
  intro name primitive listed
  have notOrdP : name ≠ "ORDP" := by rintro rfl; contradiction
  have notOrdLess : name ≠ "ORD<" := by rintro rfl; contradiction
  have agrees := compatible name primitive listed
  cases primitive <;> (simpa [ordinalInterpretation, notOrdP, notOrdLess] using agrees)

end Silmaril.Milawa.Proofs
