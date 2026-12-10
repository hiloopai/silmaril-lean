module

public import Silmaril.Machine.VirtualAddress.Order.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Silmaril.Proofs.Machine.VirtualAddress.Order.Basic

/-! # Complete lattices and preservation under address embeddings -/

@[expose] public section

namespace Silmaril.Machine.VirtualAddress.Address

variable {w v : Width} {p q : Part} {e d : Endpoints}

theorem join_le_join (x y : Halves w e) :
    join x ≤ join y ↔ Sum.Lex (· ≤ ·) (· ≤ ·) x y :=
  Proofs.join_le_join x y

/-- The unsigned order is the linear sum of the low and high orders. -/
def halvesOrderIso (w : Width) (e : Endpoints) :
    Address w .both e ≃o Lex (Halves w e) where
  toEquiv := (halvesEquiv w e).trans toLex
  map_rel_iff' := by
    intro x y
    change Sum.Lex (· ≤ ·) (· ≤ ·) x.split y.split ↔ x ≤ y
    rw [← join_le_join, join_split, join_split]

theorem bounds (x : Address w p e) : first w p e ≤ x ∧ x ≤ last w p e :=
  Proofs.bounds x

instance : BoundedOrder (Address w p e) where
  bot := first w p e
  top := last w p e
  bot_le x := (bounds x).1
  le_top x := (bounds x).2

-- Keep the pointwise operations executable when the complete order is in scope.
instance : Min (Address w p e) := inferInstance
instance : Max (Address w p e) := inferInstance
instance : Bot (Address w p e) := ⟨first w p e⟩
instance : Top (Address w p e) := ⟨last w p e⟩

/-- Arbitrary joins and meets use the finite bounded lattice construction. -/
noncomputable instance (priority := low) : CompleteLinearOrder (Address w p e) :=
  Fintype.toCompleteLinearOrder _

@[simp] theorem raw_bot : (⊥ : Address w p e).raw = firstWord w p e := rfl
@[simp] theorem raw_top : (⊤ : Address w p e).raw = lastWord w p e := rfl

theorem raw_sup (x y : Address w p e) : (x ⊔ y).raw = max x.raw y.raw := by
  change (if x.raw ≤ y.raw then y else x).raw = if x.raw ≤ y.raw then y.raw else x.raw
  split <;> rfl

theorem raw_inf (x y : Address w p e) : (x ⊓ y).raw = min x.raw y.raw := by
  change (if x.raw ≤ y.raw then x else y).raw = if x.raw ≤ y.raw then x.raw else y.raw
  split <;> rfl

theorem raw_sSup_empty : (sSup ∅ : Address w p e).raw = firstWord w p e := by
  rw [sSup_empty, raw_bot]

theorem raw_sInf_empty : (sInf ∅ : Address w p e).raw = lastWord w p e := by
  rw [sInf_empty, raw_top]

section Preservation

variable (f : Address w p e ↪o Address v q d)

theorem map_sup (x y : Address w p e) : f (x ⊔ y) = f x ⊔ f y :=
  f.monotone.map_sup x y

theorem map_inf (x y : Address w p e) : f (x ⊓ y) = f x ⊓ f y :=
  f.monotone.map_inf x y

theorem map_sSup_nonempty {s : Set (Address w p e)} (hs : s.Nonempty) :
    f (sSup s) = sSup (f '' s) :=
  (f.monotone.map_isGreatest (hs.isGreatest_csSup s.toFinite)).csSup_eq.symm

theorem map_sInf_nonempty {s : Set (Address w p e)} (hs : s.Nonempty) :
    f (sInf s) = sInf (f '' s) :=
  (f.monotone.map_isLeast (hs.isLeast_csInf s.toFinite)).csInf_eq.symm

theorem map_sSup (hb : f ⊥ = ⊥) (s : Set (Address w p e)) : f (sSup s) = sSup (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hb
  · exact map_sSup_nonempty f hs

theorem map_sInf (ht : f ⊤ = ⊤) (s : Set (Address w p e)) : f (sInf s) = sInf (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using ht
  · exact map_sInf_nonempty f hs

end Preservation

theorem widen_bot (h : w.halfSize ≤ v.halfSize) :
    widen h (⊥ : Address w .both e) = ⊥ := rfl

theorem widen_top (h : w.halfSize ≤ v.halfSize) :
    widen h (⊤ : Address w .both e) = ⊤ := rfl

theorem widen_sSup (h : w.halfSize ≤ v.halfSize) (s : Set (Address w .both e)) :
    widen h (sSup s) = sSup (widen h '' s) :=
  map_sSup (widenEmbedding h) (widen_bot h) s

theorem widen_sInf (h : w.halfSize ≤ v.halfSize) (s : Set (Address w .both e)) :
    widen h (sInf s) = sInf (widen h '' s) :=
  map_sInf (widenEmbedding h) (widen_top h) s

theorem toFull_bot_iff : (⊥ : Address w p .interior).toFull = ⊥ ↔ p = .high := by
  cases w <;> cases p <;> decide +kernel

theorem toFull_top_iff : (⊤ : Address w p .interior).toFull = ⊤ ↔ p = .low := by
  cases w <;> cases p <;> decide +kernel

theorem toFull_bot_ne : (⊥ : Address w .both .interior).toFull ≠ ⊥ := by
  simp [toFull_bot_iff]

theorem toFull_top_ne : (⊤ : Address w .both .interior).toFull ≠ ⊤ := by
  simp [toFull_top_iff]

end Silmaril.Machine.VirtualAddress.Address
