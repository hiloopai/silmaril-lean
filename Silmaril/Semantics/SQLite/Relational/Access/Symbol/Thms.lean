module

public import Silmaril.Semantics.SQLite.Relational.Access.Symbol.Defs

/-!
# Theorems for symbol footprints

## Transport laws (occurrence list)

* `SymbolUse.transport_id`: identity map preserves each use.
* `SymbolFootprint.transport_id`: identity map preserves the footprint.
* `SymbolFootprint.transport_comp`: transport composes.
* `SymbolFootprint.transport_union`: transport distributes over union.

## Algebraic laws (occurrence list)

* `SymbolFootprint.union_empty_left`, `union_empty_right`: empty is a unit.
* `SymbolFootprint.mem_union_left`, `mem_union_right`: membership in unions.

## Kind filtering

* `ofKind_subset`: filtered footprint is a subset.
* `explicits_subset`: explicit-only footprint is a subset.

## Set-view laws (hasSym on SymbolId)

These project away occurrence order, multiplicity and resolution,
giving the user's actual set view—"which symbols does the statement
depend on?"

* `SymbolFootprint.symbols_union`: projected symbols of a union are
  the append of the projected symbols.
* `SymbolFootprint.symbols_transport`: projected symbols of a
  transported footprint are the image under the rename map.
* `SymbolFootprint.not_hasSym_empty`: the empty footprint has no symbols.
* `SymbolFootprint.hasSym_union`: set union at the `SymbolId` level.
* `SymbolFootprint.hasSym_transport`: transport commutes with the set
  view—`s` is in the transported footprint iff it is the image of some
  symbol in the original.
* `SymbolFootprint.mem_symbolIds_iff`: `symbolIds` is the finite
  support of `hasSym`.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Symbol

-- ============================================================
-- § 1. Transport laws
-- ============================================================

theorem SymbolUse.transport_id (u : SymbolUse) :
    u.transport .id = u := by
  cases u; rfl

theorem SymbolFootprint.transport_id (f : SymbolFootprint) :
    f.transport .id = f := by
  cases f with | mk uses =>
  simp only [SymbolFootprint.transport, SymbolFootprint.mk.injEq]
  induction uses with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map, List.cons.injEq]
    exact ⟨SymbolUse.transport_id u, ih⟩

theorem SymbolUse.transport_comp (f g : SignatureMap) (u : SymbolUse) :
    (u.transport g).transport f = u.transport (f.comp g) := by
  cases u; rfl

theorem SymbolFootprint.transport_comp (fp : SymbolFootprint)
    (f g : SignatureMap) :
    (fp.transport g).transport f = fp.transport (f.comp g) := by
  cases fp with | mk uses =>
  simp only [SymbolFootprint.transport, SymbolFootprint.mk.injEq]
  induction uses with
  | nil => rfl
  | cons u us ih =>
    simp only [List.map, List.cons.injEq]
    exact ⟨SymbolUse.transport_comp f g u, ih⟩

theorem SymbolFootprint.transport_union (f₁ f₂ : SymbolFootprint)
    (m : SignatureMap) :
    (f₁ ++ f₂).transport m = f₁.transport m ++ f₂.transport m := by
  cases f₁ with | mk uses₁ =>
  cases f₂ with | mk uses₂ =>
  simp only [Append.append, SymbolFootprint.union, SymbolFootprint.transport,
             SymbolFootprint.mk.injEq, List.map_append]

-- ============================================================
-- § 2. Algebraic laws
-- ============================================================

theorem SymbolFootprint.union_empty_left (f : SymbolFootprint) :
    SymbolFootprint.empty ++ f = f := by
  cases f; simp [SymbolFootprint.empty, Append.append, SymbolFootprint.union]

theorem SymbolFootprint.union_empty_right (f : SymbolFootprint) :
    f ++ SymbolFootprint.empty = f := by
  cases f
  simp [SymbolFootprint.empty, Append.append, SymbolFootprint.union, List.append_nil]

theorem SymbolFootprint.mem_union_left {u : SymbolUse} {f₁ f₂ : SymbolFootprint}
    (h : u ∈ f₁) : u ∈ (f₁ ++ f₂) :=
  List.mem_append_left _ h

theorem SymbolFootprint.mem_union_right {u : SymbolUse} {f₁ f₂ : SymbolFootprint}
    (h : u ∈ f₂) : u ∈ (f₁ ++ f₂) :=
  List.mem_append_right _ h

-- ============================================================
-- § 3. Kind filtering
-- ============================================================

/-- Every use in a kind-filtered footprint was in the original. -/
theorem SymbolFootprint.ofKind_subset (f : SymbolFootprint) (k : SymbolKind) :
    ∀ u ∈ (f.ofKind k).uses, u ∈ f.uses :=
  fun u h => List.mem_of_mem_filter h

/-- Every use in the explicits-only footprint was in the original. -/
theorem SymbolFootprint.explicits_subset (f : SymbolFootprint) :
    ∀ u ∈ f.explicits.uses, u ∈ f.uses :=
  fun u h => List.mem_of_mem_filter h

-- ============================================================
-- § 4. Transport preserves resolution
-- ============================================================

/-- Transport never changes how a symbol was resolved (explicit, implicit,
    default).  Only the symbol identity changes. -/
theorem SymbolUse.transport_resolution (m : SignatureMap) (u : SymbolUse) :
    (u.transport m).resolution = u.resolution := by
  cases u; rfl

/-- A `SignatureMap` that preserves the kind of every symbol. -/
def SignatureMap.PreservesKind (m : SignatureMap) : Prop :=
  ∀ sym, (m.rename sym).kind = sym.kind

/-- The identity map preserves kind. -/
theorem SignatureMap.id_preservesKind : SignatureMap.id.PreservesKind :=
  fun _ => rfl

/-- A `renameFn` map preserves kind (it only changes names). -/
theorem SignatureMap.renameFn_preservesKind (f : String → String) :
    (SignatureMap.renameFn f).PreservesKind :=
  fun _ => rfl

/-- When a signature map preserves kind, transport preserves the
    symbol kind of each use. -/
theorem SymbolUse.transport_kind_of_preserves
    {m : SignatureMap} (hm : m.PreservesKind) (u : SymbolUse) :
    (u.transport m).symbol.kind = u.symbol.kind :=
  hm u.symbol

-- ============================================================
-- § 5. Set-view laws (hasSym on SymbolId)
--
-- These project away occurrence order, multiplicity and resolution
-- and state the laws on `SymbolId` membership — the caller's
-- primary set view.
-- ============================================================

/-- Projected symbols of a union are the append of the parts. -/
theorem SymbolFootprint.symbols_union (f₁ f₂ : SymbolFootprint) :
    (f₁ ++ f₂).symbols = f₁.symbols ++ f₂.symbols := by
  cases f₁ with | mk uses₁ =>
  cases f₂ with | mk uses₂ =>
  simp only [symbols, Append.append, SymbolFootprint.union, List.map_append]

/-- Projected symbols of a transported footprint are the image under
    the signature map's rename. -/
theorem SymbolFootprint.symbols_transport (f : SymbolFootprint) (m : SignatureMap) :
    (f.transport m).symbols = f.symbols.map m.rename := by
  cases f with | mk uses =>
  simp only [symbols, transport, List.map_map]
  rfl

/-- The empty footprint has no symbols. -/
theorem SymbolFootprint.not_hasSym_empty (s : SymbolId) :
    ¬ SymbolFootprint.empty.hasSym s :=
  List.not_mem_nil s

/-- Union at the `SymbolId` level is set union: `s` is in the combined
    footprint iff it is in either part. -/
theorem SymbolFootprint.hasSym_union (f₁ f₂ : SymbolFootprint) (s : SymbolId) :
    (f₁ ++ f₂).hasSym s ↔ f₁.hasSym s ∨ f₂.hasSym s := by
  simp only [hasSym, symbols_union, List.mem_append]

/-- Transport commutes with the set view: `s` is in the transported
    footprint iff it is the image of some symbol in the original. -/
theorem SymbolFootprint.hasSym_transport (f : SymbolFootprint) (m : SignatureMap)
    (s : SymbolId) :
    (f.transport m).hasSym s ↔ ∃ s', f.hasSym s' ∧ m.rename s' = s := by
  simp only [hasSym, symbols_transport, List.mem_map]

/-- `symbolIds` is the finite support of `hasSym`. -/
theorem SymbolFootprint.mem_symbolIds_iff (f : SymbolFootprint) (s : SymbolId) :
    s ∈ f.symbolIds ↔ f.hasSym s := by
  simp only [symbolIds, hasSym, List.mem_dedup]

end Silmaril.SQLite.Relational.Symbol
