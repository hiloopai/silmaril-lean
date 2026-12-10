module

public import Silmaril.Logic.Isabelle.Logics.CCL.Coinduction.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Coinduction.Regular

/-! # Finite coinduction and completeness on regular lazy data -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open Computational
variable {k m : ℕ}

theorem sub_quote (t : Term) (σ : Fin k → FOL.Term m) : (quote t).subst σ = quote t :=
  Proofs.Logic.Isabelle.Logics.CCL.Coinduction.sub_quote t σ

theorem sub_quoteSet (a : SetExp) (σ : Fin k → FOL.Term m) : (quoteSet a).subst σ = quoteSet a :=
  Proofs.Logic.Isabelle.Logics.CCL.Coinduction.sub_quoteSet a σ

theorem finite_mem {t : Term} {xs : List Term} (h : t ∈ xs) :
    objectSystem.derives [] (seq (member t (.finite xs))) :=
  Proofs.Logic.Isabelle.Logics.CCL.Coinduction.finite_mem h

theorem finite_subset (xs : List Term) (a : SetExp)
    (h : ∀ t ∈ xs, objectSystem.derives [] (seq (member t a))) :
    objectSystem.derives [] (seq (included (.finite xs) a)) :=
  Proofs.Logic.Isabelle.Logics.CCL.Coinduction.finite_subset xs a h

variable {q : Bool} {rows states : List Term} {s t row : Term}

theorem coinduct_rows (step : ∀ x ∈ rows, Progress q rows x) (start : row ∈ rows) :
    objectSystem.derives [] (seq (member row (.gfp (.gen q)))) :=
  Proofs.Logic.Isabelle.Logics.CCL.Coinduction.coinduct_rows step start

theorem finite_eq (step : ∀ x ∈ rows, Progress true rows x) (start : Term.pair s t ∈ rows) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (equal s t))) :=
  object_pure (Deduces.mp (Deduces.right (Law.EQ_iff s t).object) (coinduct_rows step start))

theorem finite_po (step : ∀ x ∈ rows, Progress false rows x) (start : Term.pair s t ∈ rows) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (po s t))) :=
  object_pure (Deduces.mp (Deduces.right (Law.PO_iff s t).object) (coinduct_rows step start))

/-- Complete for order on a finite graph of lazy pairs, bits and explicit bottom. -/
theorem regular_order_iff (closed : Regular states) (hs : s ∈ states) (ht : t ∈ states) :
    Below s t ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (po s t))) :=
  ⟨fun h => object_pure (Proofs.Logic.Isabelle.Logics.CCL.Coinduction.regular_below closed hs ht h),
    fun d => (valid_po standard s t).mp (pure_sound standard d)⟩

/-- Infinite unfoldings are allowed. The restriction is on the number of distinct states. -/
theorem regular_equality_iff (closed : Regular states) (hs : s ∈ states) (ht : t ∈ states) :
    Equiv s t ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq (equal s t))) :=
  ⟨fun h => object_pure (Proofs.Logic.Isabelle.Logics.CCL.Coinduction.regular_equal closed hs ht h),
    fun d => (valid_equal standard s t).mp (pure_sound standard d)⟩

end Silmaril.Logic.Isabelle.Logics.CCL
