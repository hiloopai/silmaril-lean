module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Defs

/-! # A new slot cannot inherit an outer key with the same name -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty Ctx)
open Elaboration

variable {w : World} {ns : Namespace} {ps ls xs : List String} {p : Surface.Pattern} {g : Option (Ty ps.length)}
  {Γ : Ctx ps.length ls.length} {ctx : Ctx ps.length xs.length}
  (ks : Hints w ns ps p g) (δ : Shape.Locals Γ) (i : Fin xs.length)

/-- Whatever the outer environment, a new slot needs a projection
from this row and its own name. The key lowers to this exact carrier. -/
theorem Hints.origin (hi : i.val < xs.length - ls.length) {k}
    (h : ks.extend (ls := ls) δ xs ctx i = some k) :
    Projects w ns ps p g (xs.get i) k.val ∧ TupleShape.lower k.val = ctx i := by
  rw [Hints.extend, ite_eq_left hi, Option.map_eq_some_iff] at h
  obtain ⟨v, _, rfl⟩ := h
  exact ⟨v.property, v.val.property.2⟩

/-- Old slots are independent of the pattern, even under shadowing. -/
theorem Hints.suffix (hi : xs.length - ls.length ≤ i.val) :
    ks.extend (ls := ls) δ xs ctx i = δ.forward (ls := ls) xs ctx i := by
  rw [Hints.extend, ite_eq_right (Nat.not_lt.mpr hi)]

theorem Projects.binder {s x y k} (h : Projects w ns ps ⟨s, .app ⟨x, []⟩ []⟩ g y k) :
    x.val = y ∧ g = some k := by cases h; exact ⟨rfl, rfl⟩

/-- Each source argument comes from the same specialized result. -/
theorem Projects.argument_iff {s path q qs a x k} :
    Projects w ns ps ⟨s, .app path (q :: qs)⟩ (some a) x k ↔
      ∃ ts, ts.length = (q :: qs).length ∧ Domains w ns path a ts ∧
        ∃ i : Fin (q :: qs).length, Projects w ns ps ((q :: qs).get i) ts[i.val]? x k := by
  constructor
  · intro h; cases h with | argument i len ok sub => exact ⟨_, len, ok, i, sub⟩
  · rintro ⟨_, len, ok, i, sub⟩; exact .argument i len ok sub

/-- The same substitution gives both the grouped and the runtime
selector types, including repeated parameters. -/
theorem Selects.lowered {n r} {a b : Ty n} (h : Selects ns r a b) :
    ∃ f, ns.HasSelectorAt r a f ∧ ∃ τ : Fin f.scheme.arity → Ty n,
      (∀ i, TupleShape.Valid (τ i)) ∧ f.key.val.subst τ = .arr a b ∧
      f.scheme.body.subst (fun i => TupleShape.lower (τ i)) = .arr (TupleShape.lower a) (TupleShape.lower b) := by
  obtain ⟨f, hf, τ, hτ, ht⟩ := h
  refine ⟨f, hf, τ, hτ, ht, ?_⟩
  simpa only [TupleShape.lower_subst, f.key.property.2, TupleShape.lower] using congrArg TupleShape.lower ht

/-- Only the named selector applied to this record type can supply
the key to the pattern at that original field position. -/
theorem Projects.field_iff {s fs a x k} :
    Projects w ns ps ⟨s, .record fs⟩ (some a) x k ↔
      ∃ i : Fin fs.length, ∃ b, Selects ns (fs.get i).1 a b ∧
        Projects w ns ps (fs.get i).2 (some b) x k := by
  constructor
  · intro h; cases h with | field i ok sub => exact ⟨i, _, ok, sub⟩
  · rintro ⟨i, _, ok, sub⟩; exact .field i ok sub

/-- Invert a projection from a whole tuple. Its component is determined
by the original grouping, including when an entire subtuple is bound. -/
theorem Projects.tuple_iff {s qs x k} :
    Projects w ns ps ⟨s, .tuple qs⟩ g x k ↔
      (∀ ts ∈ g.bind Shape.parts, ts.length = qs.length) ∧ ∃ j : Fin qs.length,
        Projects w ns ps (qs.get j) ((g.bind Shape.parts).bind (·[j.val]?)) x k := by
  constructor
  · intro h; cases h with | tuple j ok sub => exact ⟨ok, j, sub⟩
  · rintro ⟨ok, j, sub⟩; exact .tuple j ok sub

/-- All positions of the vector have the same element key. -/
theorem Projects.vector_iff {s qs a x k} :
    Projects w ns ps ⟨s, .vector qs⟩ (some a) x k ↔
      ∃ b, a = Numeric.Vector.vec b qs.length ∧
        ∃ i : Fin qs.length, Projects w ns ps (qs.get i) (some b) x k := by
  constructor
  · intro h; cases h with | vector i eq sub => exact ⟨_, eq, i, sub⟩
  · rintro ⟨_, eq, i, sub⟩; exact .vector i eq sub

/-- Each segment has the original element key and its own width.
The sum of the widths is the width of the input. -/
theorem Projects.segment_iff {s qs a x k} :
    Projects w ns ps ⟨s, .vectorConcat qs⟩ (some a) x k ↔
      ∃ b, ∃ ws : Fin qs.length → Nat, a = Numeric.Vector.vec b (List.ofFn ws).sum ∧
        ∃ i : Fin qs.length, Projects w ns ps (qs.get i) (some (Numeric.Vector.vec b (ws i))) x k := by
  constructor
  · intro h; cases h with | segment ws i eq sub => exact ⟨_, ws, eq, i, sub⟩
  · rintro ⟨_, ws, eq, i, sub⟩; exact .segment ws i eq sub

theorem Projects.cons_iff {s h t x k} :
    Projects w ns ps ⟨s, .cons h t⟩ g x k ↔
      Projects w ns ps h (element g) x k ∨ Projects w ns ps t g x k := by
  constructor
  · intro p; cases p with | head a => exact .inl a | tail b => exact .inr b
  · exact fun p => p.elim .head .tail

end Silmaril.Logic.Lem.Pattern.Linker.Keys
