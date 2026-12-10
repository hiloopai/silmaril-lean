module

public import Silmaril.Numeric.Expansion.Linear.FastSum.Defs
public import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.Pass
import Silmaril.Proofs.Numeric.Expansion.Linear.FastSum.Mass

/-! # A priori shape of the fast sum

Standard strong inputs suffice for ordinary nonoverlap. One spare
significand bit suffices for nonadjacency and hence strong nonoverlap.
See `FastSum.Binary64.Thms` for the instantiation and counterexample.
-/

public section

namespace Silmaril.Numeric.Expansion.Linear.FastSum

variable {α : Type} {o : Ops α} {b : Bands α} {f : Fast α} {p w : ℤ}
variable {xs ys zs : List α}

theorem Step.touching {x y : α} {r : Pair α} (h : Step o b p 1 x y r) : Step o b p 0 x y r :=
  ⟨h.exactSum, h.high, h.low, fun hn => by have := h.gap hn; omega, h.threshold⟩

theorem Laws.touching (s : Laws o b f p 1) : Laws o b f p 0 :=
  ⟨fun x y r h => (s.sum x y r h).touching, fun x y r hm h => (s.fast x y r hm h).touching⟩

/-- Absolute mass version of the prefix bound in Shewchuk's Lemma 15. -/
theorem merge_budget (hb : Fits o b) (tight : TightHigh o b) (hw : 2 ≤ w)
    (hx : Shape o b .strong xs) (hy : Shape o b .strong ys)
    (wx : Width b w xs) (wy : Width b w ys) : Budget o b w 0 (merge o xs ys) :=
  Proofs.Numeric.Expansion.Linear.FastSum.merge_budget hb tight hw hx hy wx wy

theorem normal_of_budget (hb : Fits o b) (s : Laws o b f p 0)
    (hm : Budget o b p 0 (merge o xs ys)) (h : fastSumRaw? o f xs ys = some zs) :
    Normal o b zs :=
  Proofs.Numeric.Expansion.Linear.FastSum.normal_of_budget hb s hm h

theorem nonadjacent_of_budget (hb : Fits o b) (s : Laws o b f p 1)
    (hm : Budget o b (p - 1) 0 (merge o xs ys)) (h : fastSumRaw? o f xs ys = some zs) :
    Shape o b .nonadjacent zs :=
  Proofs.Numeric.Expansion.Linear.FastSum.nonadjacent_of_budget hb s hm h

/-- No assumption on overlap between the two lists. -/
theorem normal (hb : Fits o b) (tight : TightHigh o b) (hp : 2 ≤ p) (s : Laws o b f p 0)
    (hx : Shape o b .strong xs) (hy : Shape o b .strong ys)
    (wx : Width b p xs) (wy : Width b p ys) (h : fastSumRaw? o f xs ys = some zs) :
    Normal o b zs :=
  normal_of_budget hb s (merge_budget hb tight hp hx hy wx wy) h

/-- Only the input widths are restricted. Intermediate words may use all p bits. -/
theorem nonadjacent (hb : Fits o b) (tight : TightHigh o b) (hp : 3 ≤ p) (s : Laws o b f p 1)
    (hx : Shape o b .strong xs) (hy : Shape o b .strong ys)
    (wx : Width b (p - 1) xs) (wy : Width b (p - 1) ys) (h : fastSumRaw? o f xs ys = some zs) :
    Shape o b .nonadjacent zs :=
  nonadjacent_of_budget hb s (merge_budget hb tight (by omega) hx hy wx wy) h

/-- On this input domain the output validator can be dropped, including on failure. -/
theorem checked_eq_raw (hb : Fits o b) (s : Laws o b f p 1)
    (hx : Shape o b .strong xs) (hy : Shape o b .strong ys)
    (hm : Budget o b (p - 1) 0 (merge o xs ys)) :
    fastSum? o f b xs ys = fastSumRaw? o f xs ys := by
  cases h : fastSumRaw? o f xs ys with
  | none => simp [fastSum?, h]
  | some zs => exact fastSum_iff.mpr ⟨hx, hy, h, nonadjacent_strong (nonadjacent_of_budget hb s hm h)⟩

end Silmaril.Numeric.Expansion.Linear.FastSum
