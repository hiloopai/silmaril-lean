module

public import Silmaril.Semantics.FunctionBag.Footprint.Defs
import Silmaril.Semantics.Footprint.Thms

public section
namespace Silmaril.Semantics.FunctionBag.Footprint.Proofs

theorem mem_footprint_definitions {ABI Effect Body Residual : Type} {s : Shape ABI Effect}
    (bag : Bag s Body Residual) (key : FunctionId → Body → Option String) (d : DefinitionKey) :
    d ∈ (bag.footprint key).definitions ↔
      ∃ h : d.member ∈ s.members, key d.member (bag.body ⟨d.member, h⟩) = some d.symbol := by
  rcases d with ⟨symbol, member⟩
  simp only [Bag.footprint, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists,
    Option.map_eq_some_iff, DefinitionKey.mk.injEq]
  constructor
  · rintro ⟨_, h, _, observed, rfl, rfl⟩
    exact ⟨h, observed⟩
  · rintro ⟨h, observed⟩
    exact ⟨member, h, symbol, observed, rfl, rfl⟩

variable {ABI Effect Place : Type} [DecidableEq ABI] [DecidableEq Effect]
variable {left right upper : Footprint ABI Effect}

open Silmaril.Semantics.Footprint.Rows (mem_mergeRows nodup_map_mergeRows)

theorem merge_subset_iff :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper :=
  Silmaril.Semantics.Footprint.Rows.merge_subset_iff
    (left := left.rows) (right := right.rows) (upper := upper.rows)

private theorem merge_valid (lv : left.Valid) (rv : right.Valid) (uv : upper.Valid)
    (lu : left.Subset upper) (ru : right.Subset upper) : (left.merge right).Valid := by
  obtain ⟨_, defs, _, exports, wires, _⟩ := merge_subset_iff.mpr ⟨lu, ru⟩
  obtain ⟨⟨lm, li, lo, lwEnds, liEnds, loEnds⟩, ldNames, ldMembers, ldEnds, _, _, _⟩ := lv
  obtain ⟨⟨rm, ri, ro, rwEnds, riEnds, roEnds⟩, rdNames, rdMembers, rdEnds, _, _, _⟩ := rv
  obtain ⟨⟨um, ui, uo, _, _, _⟩, udNames, udMembers, _, owners, offers, targets⟩ := uv
  obtain ⟨luMembers, luDefs, luImports, luExports, _, _⟩ := lu
  obtain ⟨ruMembers, ruDefs, ruImports, ruExports, _, _⟩ := ru
  have memberKeys := nodup_map_mergeRows (l := left.shape.members) (r := right.shape.members)
    (u := upper.shape.members) id (by simpa using lm) (by simpa using rm) (by simpa using um)
    luMembers ruMembers
  refine ⟨⟨by simpa [merge, ofRows, rows, Silmaril.Semantics.Footprint.Rows.merge] using memberKeys,
    nodup_map_mergeRows (·.cut.name) li ri ui luImports ruImports,
    nodup_map_mergeRows (·.cut.name) lo ro uo luExports ruExports, ?_, ?_, ?_⟩,
    nodup_map_mergeRows DefinitionKey.symbol ldNames rdNames udNames luDefs ruDefs,
    nodup_map_mergeRows DefinitionKey.member ldMembers rdMembers udMembers luDefs ruDefs, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases mem_mergeRows.mp hw with hw | hw
    · obtain ⟨hc, ht⟩ := lwEnds w hw
      exact ⟨mem_mergeRows.mpr (.inl hc), mem_mergeRows.mpr (.inl ht)⟩
    · obtain ⟨hc, ht⟩ := rwEnds w hw
      exact ⟨mem_mergeRows.mpr (.inr hc), mem_mergeRows.mpr (.inr ht)⟩
  · intro i hi
    rcases mem_mergeRows.mp hi with hi | hi
    · obtain ⟨hc, he⟩ := liEnds i hi
      exact ⟨mem_mergeRows.mpr (.inl hc), fun e h => mem_mergeRows.mpr (.inl (he e h))⟩
    · obtain ⟨hc, he⟩ := riEnds i hi
      exact ⟨mem_mergeRows.mpr (.inr hc), fun e h => mem_mergeRows.mpr (.inr (he e h))⟩
  · intro o ho
    rcases mem_mergeRows.mp ho with ho | ho
    · obtain ⟨ht, he⟩ := loEnds o ho
      exact ⟨mem_mergeRows.mpr (.inl ht), fun e h => mem_mergeRows.mpr (.inl (he e h))⟩
    · obtain ⟨ht, he⟩ := roEnds o ho
      exact ⟨mem_mergeRows.mpr (.inr ht), fun e h => mem_mergeRows.mpr (.inr (he e h))⟩
  · intro d hd
    exact mem_mergeRows.mpr ((mem_mergeRows.mp hd).imp (ldEnds d) (rdEnds d))
  · intro d hd o ho
    exact owners d (defs hd) o (exports ho)
  · intro o ho p hp
    exact offers o (exports ho) p (exports hp)
  · intro w hw v hv
    exact targets w (wires hw) v (wires hv)

private theorem mergeClosed :
    Silmaril.Semantics.Footprint.Rows.MergeClosed
      (fun view : Rows ABI Effect => (ofRows view).Valid) :=
  fun {l r u} lv rv uv lu ru =>
    merge_valid (left := ofRows l) (right := ofRows r) (upper := ofRows u) lv rv uv lu ru

theorem compatible_iff (lv : left.Valid) (rv : right.Valid) :
    left.Compatible right ↔ ∃ upper, upper.Valid ∧ left.Subset upper ∧ right.Subset upper := by
  change Silmaril.Semantics.Footprint.Rows.Compatible
    (fun view => (ofRows view).Valid) left.rows right.rows ↔ _
  rw [Silmaril.Semantics.Footprint.Rows.compatible_iff mergeClosed
    (show (ofRows left.rows).Valid from lv) (show (ofRows right.rows).Valid from rv)]
  constructor
  · rintro ⟨view, hv, lu, ru⟩
    exact ⟨ofRows view, hv, lu, ru⟩
  · rintro ⟨view, hv, lu, ru⟩
    exact ⟨view.rows, hv, lu, ru⟩

omit [DecidableEq ABI] [DecidableEq Effect] in
theorem mem_symbols_iff_support (view : Footprint ABI Effect) (key : String) :
    key ∈ view.symbols ↔ key ∈ view.keys.support := by
  simp [symbols, keys, rows, Silmaril.Semantics.Footprint.Rows.keys,
    Silmaril.Semantics.Footprint.Keys.support, or_assoc]

omit [DecidableEq ABI] [DecidableEq Effect] in
theorem keys_disjoint (disjoint : left.Disjoint right) : left.keys.Disjoint right.keys :=
  fun key hl hr => disjoint.2 key ((mem_symbols_iff_support left key).mpr hl)
    ((mem_symbols_iff_support right key).mpr hr)

theorem no_cross_binding (disjoint : left.Disjoint right) {b : Binding ABI Effect}
    (fromLeft : b.required ∈ left.shape.imports) (fromRight : b.offered ∈ right.shape.exports) :
    ¬ b.Compatible (left.merge right).shape := by
  intro checked
  have shared : b.required.symbol ∈ left.keys.Shared right.keys :=
    Silmaril.Semantics.Footprint.Keys.shared_of_requirement_export
      ⟨b.required, fromLeft, rfl⟩ ⟨b.offered, fromRight, checked.2.2.2.1.symm⟩
  exact (Silmaril.Semantics.Footprint.Keys.disjoint_iff_no_shared.mp (keys_disjoint disjoint)) _ shared

theorem link?_eq_some_iff {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    [DecidablePred policy.permits] {placement : Place} {bindings : List (Binding ABI Effect)}
    [Decidable (policy.placed placement bindings)] {linked : Linked joined policy} :
    joined.link? policy placement bindings = some linked ↔
      linked.witness.bindings = bindings ∧ linked.witness.placement = placement := by
  constructor
  · unfold Join.link?
    split
    · dsimp only
      split
      · intro h
        cases Option.some.inj h
        exact ⟨rfl, rfl⟩
      · simp
    · simp
  · obtain ⟨⟨bs, addr, checked, permits, placed⟩, valid⟩ := linked
    rintro ⟨rfl, rfl⟩
    unfold Join.link?
    split
    · exact dite_eq_left valid
    · rename_i rejected
      exact False.elim (rejected ⟨checked, permits, placed⟩)

end Silmaril.Semantics.FunctionBag.Footprint.Proofs
