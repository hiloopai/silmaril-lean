module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision

open Silmaril.Logic.Smt

@[simp] private theorem eval_lv (v : Valuation) (n : Nat) (x : String) :
    eval v (n+1) (lv x) = some (.loaded (v.loaded (wireName x))) := rfl
@[simp] private theorem eval_iv (v : Valuation) (n : Nat) (x : String) :
    eval v (n+1) (iv x) = some (.int (v.int (wireName x))) := rfl
@[simp] private theorem eval_bv (v : Valuation) (n : Nat) (x : String) :
    eval v (n+1) (bv x) = some (.bool (v.bool (wireName x))) := rfl
@[simp] private theorem eval_lit (v : Valuation) (n : Nat) (z : Int) :
    eval v (n+1) (lit z) = some (.int z) := by
  simp [lit, app, eval]
@[simp] private theorem eval_spec (v : Valuation) (n : Nat) (z : Int) :
    eval v (n+2) (spec z) = some (.loaded (.specified z)) := by
  simp [spec, ctor, app, eval]
  rfl

@[simp] private theorem eval_eq (v : Valuation) (n : Nat) (x y : SE) :
    eval v (n+1) (eq x y) = (do return .bool (decide ((← eval v n x) = (← eval v n y)))) := rfl
@[simp] private theorem eval_conj (v : Valuation) (n : Nat) (x y : SE) :
    eval v (n+1) (conj x y) = (do
      let a ← (eval v n x).bind Value.asBool
      let b ← (eval v n y).bind Value.asBool
      return .bool (a && b)) := by
  change (do return Value.bool ((← ([x,y].mapM fun a => (eval v n a).bind Value.asBool)).all id)) = _
  simp only [List.mapM_cons, List.mapM_nil]
  generalize (eval v n x).bind Value.asBool = a
  generalize (eval v n y).bind Value.asBool = b
  cases a <;> cases b <;> simp
@[simp] private theorem eval_neg (v : Valuation) (n : Nat) (x : SE) :
    eval v (n+1) (neg x) = (do return .bool (!(← (← eval v n x).asBool))) := rfl
@[simp] private theorem eval_le (v : Valuation) (n : Nat) (x y : SE) :
    eval v (n+1) (le x y) = (do return .bool (decide ((← (← eval v n x).asInt) ≤ (← (← eval v n y).asInt)))) := rfl
@[simp] private theorem eval_ite (v : Valuation) (n : Nat) (c x y : SE) :
    eval v (n+1) (iteTerm c x y) = (do if (← (← eval v n c).asBool) then eval v n x else eval v n y) := rfl
@[simp] private theorem eval_isSpec (v : Valuation) (n : Nat) (x : String) :
    eval v (n+2) (isSpec (lv x)) = some (.bool (v.loaded (wireName x)).isSpecified) := rfl
@[simp] private theorem eval_getInt (v : Valuation) (n : Nat) (x : String) :
    eval v (n+2) (getInt (lv x)) = some (.int (v.field (v.loaded (wireName x)))) := rfl

private theorem narrow_inRange (v : Valuation) (n : Nat) (x ru du rs ds : String)
    (hr : v.int (wireName minName) ≤ v.int (wireName x) ∧ v.int (wireName x) ≤ v.int (wireName maxName)) :
    eval v (n+4) (narrow x ru du rs ds) = some (.int (v.int (wireName x))) := by
  simp [narrow, hr.1, hr.2, Value.asBool, Value.asInt]

private theorem q64_facts (v : Valuation) (cmp z : Int)
    (hc : observe v (q64 cmp) = some (.bool true))
    (hz : v.loaded (wireName primitive) = .specified z) :
    v.loaded (wireName loadArg) = .specified z ∧ v.loaded (wireName literalArg) = .specified cmp := by
  simpa [observe, q64, hz, Value.asBool] using hc

@[simp] private theorem eval_and (v : Valuation) (n : Nat) (xs : List SE) :
    eval v (n+1) (app "and" xs) =
      (do return .bool ((← xs.mapM fun a => (eval v n a).bind Value.asBool).all id)) := rfl
@[simp] private theorem eval_or (v : Valuation) (n : Nat) (xs : List SE) :
    eval v (n+1) (app "or" xs) =
      (do return .bool ((← xs.mapM fun a => (eval v n a).bind Value.asBool).any id)) := rfl

private theorem destruct_values (v : Valuation) (x y a b : String) (l r : Int)
    (hl : v.loaded (wireName x) = .specified l) (hr : v.loaded (wireName y) = .specified r)
    (h : observe v (destruct2 x y a b) = some (.bool true)) :
    v.int (wireName a) = l ∧ v.int (wireName b) = r := by
  simpa [observe, destruct2, Value.asBool, Loaded.isSpecified, Valuation.field, hl, hr] using h

private theorem eval_compare (v : Valuation) (n : Nat) (x y : String) (a b : SE) (l r p q : Int)
    (hl : v.loaded (wireName x) = .specified l) (hr : v.loaded (wireName y) = .specified r)
    (ha : eval v (n+3) a = some (.int p)) (hb : eval v (n+3) b = some (.int q)) :
    eval v (n+6) (compareLoaded x y a b) = some (.loaded (.specified (if p = q then 1 else 0))) := by
  by_cases same : p = q <;>
    simp [compareLoaded, hl, hr, ha, hb, Value.asBool, Loaded.isSpecified, same]

private theorem selected_holds {v : Valuation} {g : Capture} (h : Holds v g) {i : Nat} {e : SE}
    (he : queuedAt g i = some e) : observe v e = some (.bool true) := by
  unfold queuedAt at he
  cases hc : g.support.find? (fun c => c.slot == i) with
  | none => simp [hc] at he
  | some c =>
    have eqTerm : c.queued = e := Option.some.inj (by simpa only [hc, Option.map_some] using he)
    exact eqTerm ▸ h.2 c (List.mem_of_find?_eq_some hc)

private theorem q65_facts (v : Valuation) (z cmp : Int)
    (h : observe v q65 = some (.bool true))
    (hl : v.loaded (wireName loadArg) = .specified z) (hr : v.loaded (wireName literalArg) = .specified cmp)
    (ha : v.int (wireName loadValue) = z) (hb : v.int (wireName literalValue) = cmp)
    (za : InRange (v.int (wireName minName)) (v.int (wireName maxName)) z)
    (cb : InRange (v.int (wireName minName)) (v.int (wireName maxName)) cmp) :
    v.loaded (wireName eqLiteral) = .specified (if z = cmp then 1 else 0) ∧
      v.loaded (wireName zeroArg) = .specified 0 := by
  have a := (narrow_inRange v 55 loadValue "r_396_524!85" "dlt_395_523!84" "r_396_526!87" "dlt_395_525!86"
    (ha.symm ▸ za)).trans (congrArg (some ∘ Value.int) ha)
  have b := (narrow_inRange v 55 literalValue "r_396_528!89" "dlt_395_527!88" "r_396_530!91" "dlt_395_529!90"
    (hb.symm ▸ cb)).trans (congrArg (some ∘ Value.int) hb)
  have hcmp := eval_compare v 56 loadArg literalArg _ _ z cmp z cmp hl hr a b
  simpa [observe, q65, Value.asBool, hcmp] using h

private theorem q66_facts (v : Valuation) (z : Int)
    (h : observe v q66 = some (.bool true))
    (hl : v.loaded (wireName eqLiteral) = .specified z) (hr : v.loaded (wireName zeroArg) = .specified 0)
    (ha : v.int (wireName eqLiteralValue) = z) (hb : v.int (wireName zeroValue) = 0)
    (za : InRange (v.int (wireName minName)) (v.int (wireName maxName)) z)
    (cb : InRange (v.int (wireName minName)) (v.int (wireName maxName)) 0) :
    v.loaded (wireName tested) = .specified (if z = 0 then 1 else 0) := by
  have a := (narrow_inRange v 56 eqLiteralValue "r_396_536!97" "dlt_395_535!96" "r_396_538!99" "dlt_395_537!98"
    (ha.symm ▸ za)).trans (congrArg (some ∘ Value.int) ha)
  have b := (narrow_inRange v 56 zeroValue "r_396_540!101" "dlt_395_539!100" "r_396_542!103" "dlt_395_541!102"
    (hb.symm ▸ cb)).trans (congrArg (some ∘ Value.int) hb)
  have hcmp := eval_compare v 57 eqLiteral zeroArg _ _ z 0 z 0 hl hr a b
  simpa [observe, q66, hcmp] using h

private theorem q41_facts (v : Valuation) (z : Int)
    (h : observe v q41 = some (.bool true)) (hz : v.loaded (wireName tested) = .specified z) :
    v.int (wireName testedValue) = z := by
  simpa [observe, q41, hz, Valuation.field, Loaded.isSpecified, Value.asBool] using h

private theorem q42_facts (v : Valuation) (z : Int)
    (h : observe v q42 = some (.bool true)) (hz : v.loaded (wireName tested) = .specified z)
    (hv : v.int (wireName testedValue) = z) :
    v.bool (wireName condition) = !(decide (z = 1)) := by
  simpa [observe, q42, hz, hv, Loaded.isSpecified, Value.asBool] using h

theorem decisionValueProof {g : Capture} {cmp : Int} {read : SE} (m : Matches g cmp read)
    (v : Valuation) (h : Holds v g) {lo hi z : Int}
    (bounds : Bounds v lo hi) (low : lo ≤ 0) (high : 1 ≤ hi)
    (hz : InRange lo hi z) (hc : InRange lo hi cmp)
    (load : observe v read = some (.loaded (.specified z))) :
    observe v g.positive = some (.bool (decide (z = cmp))) := by
  obtain ⟨r, pos, d, c41, c52, c62, c64, c65, c66⟩ := m
  have input : v.loaded (wireName primitive) = .specified z := by simpa [r, observe] using load
  have h₀ := q64_facts v cmp z (selected_holds h c64) input
  have h₁ := destruct_values v loadArg literalArg loadValue literalValue z cmp h₀.1 h₀.2
    (selected_holds h c62)
  have range (x : Int) (hx : InRange lo hi x) :
      InRange (v.int (wireName minName)) (v.int (wireName maxName)) x :=
    bounds.1.symm ▸ bounds.2.symm ▸ hx
  have h₂ := q65_facts v z cmp (selected_holds h c65) h₀.1 h₀.2 h₁.1 h₁.2 (range z hz) (range cmp hc)
  let first := if z = cmp then (1 : Int) else 0
  have h₃ := destruct_values v eqLiteral zeroArg eqLiteralValue zeroValue first 0 h₂.1 h₂.2
    (selected_holds h c52)
  have hz₀ : InRange lo hi 0 := ⟨low, by omega⟩
  have hz₁ : InRange lo hi 1 := ⟨by omega, high⟩
  have hf : InRange lo hi first := by
    by_cases e : z = cmp
    · simpa [first, e] using hz₁
    · simpa [first, e] using hz₀
  have h₄ := q66_facts v first (selected_holds h c66) h₂.1 h₂.2 h₃.1 h₃.2 (range _ hf) (range _ hz₀)
  have h₅ := q41_facts v _ (selected_holds h c41) h₄
  have h₆ := q42_facts v _ (d ▸ h.1) h₄ h₅
  by_cases e : z = cmp <;> simp [observe, pos, h₆, first, e]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision
