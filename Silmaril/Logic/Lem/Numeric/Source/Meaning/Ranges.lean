module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Thms

/-! # Interpreting repeated size variables and entire constraint lists -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning

/-- A named presentation of a slot assignment. The default is never
used at a variable occurrence licensed by `LengthOf`. -/
def named (xs : List String) (ν : Assignment xs.length) (x : String) : Nat :=
  if h : xs.idxOf x < xs.length then ν ⟨xs.idxOf x, h⟩ else 0

variable {xs : List String} (unique : xs.Nodup) (ν : Assignment xs.length)

include unique in
theorem named_get : (fun i => named xs ν (xs.get i)) = ν := by
  funext i
  simp only [named, List.get_eq_getElem, unique.idxOf_getElem, i.isLt, dite_true]

include unique in
theorem Position.written {x k} (p : Position xs ν x k) : k = lengthValue (named xs ν) x.val := by
  obtain ⟨a, src, rfl⟩ := p
  simpa only [named_get unique ν] using src.eval (named xs ν)

include unique in
theorem Position.repeated {x y a b} (p : Position xs ν x a) (q : Position xs ν y b) (same : x.val = y.val) :
    a = b := by rw [p.written unique ν, q.written unique ν, same]

include unique in
theorem ranges_iff {rs cs} (h : RangesOf xs rs cs) :
    Satisfies cs ν ↔ ∀ r ∈ rs, rangeHolds (named xs ν) r := by
  simpa only [named_get unique ν] using h.holds_iff (named xs ν)

/-- Admission at an arbitrary assignment requires every written range,
even those mentioning parameters absent from the result type. -/
theorem admits_iff {ns spec sig} (h : SpecifiesIn ns spec sig) (ν : Assignment sig.params.sizes.length) :
    Satisfies sig.scheme.ranges ν ↔
      ∀ r ∈ (spec.quant.getD ⟨[], [], []⟩).ranges, rangeHolds (named sig.params.sizes ν) r :=
  ranges_iff h.2.2.2.1 ν h.2.2.2.2.1

end Silmaril.Logic.Lem.Numeric.Source.Meaning
