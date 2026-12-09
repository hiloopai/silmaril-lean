module

public import Silmaril.Formats.Compression.Lossless.Order.Defs
public import Mathlib.Order.GaloisConnection.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Order

/-! The order layer of codec tables: extension, family and partial-map
lattices, the fixed-support fiber embedding, and the bottom-fill adjunctions. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

variable {K : Type}

/-- Extension inclusion is the lattice order. -/
theorem ext_le_iff {e f : Rel α} : e.le f ↔ e ≤ f := by
  apply Proofs.Formats.Compression.Lossless.Order.ext_le_iff

/-- Union is the lattice join. -/
theorem union_eq_sup (e f : Rel α) : e.union f = e ⊔ f := by
  apply Proofs.Formats.Compression.Lossless.Order.union_eq_sup

/-- Intersection is the lattice meet. -/
theorem inter_eq_inf (e f : Rel α) : e.inter f = e ⊓ f := by
  apply Proofs.Formats.Compression.Lossless.Order.inter_eq_inf

/-- The empty extension is bottom. -/
theorem empty_eq_bot : (Rel.empty : Rel α) = ⊥ := by
  apply Proofs.Formats.Compression.Lossless.Order.empty_eq_bot

/-- The `Option` order on extensions: missing is below everything, and present compares extensions. -/
theorem withBot_le_iff (a b : WithBot (Rel α)) :
    a ≤ b ↔ ∀ e, a = some e → ∃ f, b = some f ∧ e ≤ f := by
  apply Proofs.Formats.Compression.Lossless.Order.withBot_le_iff

/-- Table inclusion is the pointwise `WithBot` order of the partial maps. -/
theorem table_le_iff {t u : Table α K} : t.le u ↔ t.toPMap ≤ u.toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.table_le_iff

/-- Table join is the pointwise join (support union). -/
theorem toPMap_join (t u : Table α K) : (t.join u).toPMap = t.toPMap ⊔ u.toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.toPMap_join

/-- Table meet is the pointwise meet (support intersection). -/
theorem toPMap_meet (t u : Table α K) : (t.meet u).toPMap = t.toPMap ⊓ u.toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.toPMap_meet

/-- Missing is strictly below present-but-empty. -/
theorem missing_lt_empty : (⊥ : WithBot (Rel α)) < ((⊥ : Rel α) : WithBot (Rel α)) := by
  apply Proofs.Formats.Compression.Lossless.Order.missing_lt_empty

/-- Finite tables have no top when the name type is infinite. -/
theorem no_top (infinite : ∀ l : List K, ∃ k, k ∉ l) : ¬ ∃ top : Table α K, ∀ t : Table α K, t.le top := by
  apply Proofs.Formats.Compression.Lossless.Order.no_top; assumption

section Register

variable {S : Type} [DecidableEq K] {emb : S → K} {elems : List S}

/-- Registering binds every listed name to its extension. -/
theorem lookup_register (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    (F : Family α S) : (register emb elems F).lookup (emb s) = some (F s) := by
  apply Proofs.Formats.Compression.Lossless.Order.lookup_register <;> assumption

/-- Registering preserves joins. -/
theorem register_toPMap_join (F G : Family α S) :
    ((register emb elems F).join (register emb elems G)).toPMap = (register emb elems (F ⊔ G)).toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.register_toPMap_join

/-- Registering preserves meets. -/
theorem register_toPMap_meet (F G : Family α S) :
    ((register emb elems F).meet (register emb elems G)).toPMap = (register emb elems (F ⊓ G)).toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.register_toPMap_meet

/-- Registering is an order embedding of the fixed-support fiber. -/
theorem register_le_iff (injective : Function.Injective emb) (complete : ∀ s, s ∈ elems)
    {F G : Family α S} : (register emb elems F).le (register emb elems G) ↔ F ≤ G := by
  apply Proofs.Formats.Compression.Lossless.Order.register_le_iff <;> assumption

/-- Registering keeps explicit bottoms bound (not missing). -/
theorem register_bottom_bound (injective : Function.Injective emb) {s : S} (mem : s ∈ elems)
    {F : Family α S} (bottom : F s = ⊥) :
    (register emb elems F).lookup (emb s) = some ⊥ := by
  apply Proofs.Formats.Compression.Lossless.Order.register_bottom_bound <;> assumption

end Register

/-- Bottom fill is left adjoint to `fullyPresent`. -/
theorem fill_le_iff {P : PMap α K} {t : Family α K} : fill P ≤ t ↔ P ≤ fullyPresent t := by
  apply Proofs.Formats.Compression.Lossless.Order.fill_le_iff

/-- `fill ⊣ fullyPresent`. -/
theorem gc_fill_fullyPresent : GaloisConnection (fill (α := α) (K := K)) fullyPresent :=
  Proofs.Formats.Compression.Lossless.Order.gc_fill_fullyPresent

/-- `pruneBottom` is left adjoint to bottom fill. -/
theorem pruneBottom_le_iff {t : Family α K} {P : PMap α K} : pruneBottom t ≤ P ↔ t ≤ fill P := by
  apply Proofs.Formats.Compression.Lossless.Order.pruneBottom_le_iff

/-- `pruneBottom ⊣ fill`. -/
theorem gc_pruneBottom_fill : GaloisConnection (pruneBottom (α := α) (K := K)) fill :=
  Proofs.Formats.Compression.Lossless.Order.gc_pruneBottom_fill

/-- `fullyPresent` is a section of `fill`. -/
theorem fill_fullyPresent (t : Family α K) : fill (fullyPresent t) = t := by
  apply Proofs.Formats.Compression.Lossless.Order.fill_fullyPresent

/-- `pruneBottom` is a section of `fill`. -/
theorem fill_pruneBottom (t : Family α K) : fill (pruneBottom t) = t := by
  apply Proofs.Formats.Compression.Lossless.Order.fill_pruneBottom

/-- `fullyPresent` is an order embedding. -/
theorem fullyPresent_le_iff {t u : Family α K} : fullyPresent t ≤ fullyPresent u ↔ t ≤ u := by
  apply Proofs.Formats.Compression.Lossless.Order.fullyPresent_le_iff

/-- Bottom fill identifies missing with present-but-empty. -/
theorem fill_identifies_bottom :
    fill (fun _ : K => (⊥ : WithBot (Rel α))) = fill (fun _ : K => ((⊥ : Rel α) : WithBot (Rel α))) := by
  apply Proofs.Formats.Compression.Lossless.Order.fill_identifies_bottom

/-- …whereas the partial maps differ. -/
theorem missing_ne_empty (k : K) :
    (fun _ : K => (⊥ : WithBot (Rel α))) k ≠ (fun _ : K => ((⊥ : Rel α) : WithBot (Rel α))) k := by
  apply Proofs.Formats.Compression.Lossless.Order.missing_ne_empty <;> assumption

/-- The finite-support restriction of `pruneBottom ⊣ fill`. -/
theorem table_pruneBottom_le_iff {t : Family α K} {support : List K} {finite : FiniteNonbottom t support}
    {P : Table α K} : (Table.pruneBottom t support finite).le P ↔ t ≤ fill P.toPMap := by
  apply Proofs.Formats.Compression.Lossless.Order.table_pruneBottom_le_iff



end Silmaril.Formats.Compression.Lossless
