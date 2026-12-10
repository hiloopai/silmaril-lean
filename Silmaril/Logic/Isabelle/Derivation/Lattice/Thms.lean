module

public import Silmaril.Logic.Isabelle.Derivation.Lattice.Defs

@[expose] public section

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig)

variable {A B : Axioms}

theorem mem_closure (A : Axioms) (S : HolSig) (φ : Sentence S) :
    φ ∈ (closure A).obj S ↔ (logic.{0} A).Derives S ∅ φ := by
  change Derives (∅ ∪ A.obj S) [] [] φ.val ↔ Derives (A.obj S ∪ ∅) [] [] φ.val
  erw [Set.empty_union, Set.union_empty]

theorem Included.global (h : Included A B) (S : HolSig) (P : Set (Sentence S)) (φ : Sentence S) :
    (logic.{0} A).Derives S P φ → (logic.{0} B).Derives S P φ :=
  h (.global S P) φ.val

/-- Cutting in closed proofs suffices even below binders and local assumptions. -/
theorem included_of_axioms (h : A ≤ closure B) : Included A B :=
  fun x _ d => Derives.map_cut d (le_refl x.sig) fun φ hm =>
    hm.elim (fun ha => (logic.{0} B).mono _ (Set.empty_subset _) ((mem_closure B _ φ).1 (h _ ha)))
      (fun hp => .extra φ (.inr hp))

theorem included_iff_axioms : Included A B ↔ A ≤ closure B :=
  ⟨fun h S φ ha => (mem_closure B S φ).2 (h.global S ∅ φ (.extra φ (.inl ha))),
    included_of_axioms⟩

theorem included_iff_global : Included A B ↔ ∀ S P φ,
    (logic.{0} A).Derives S P φ → (logic.{0} B).Derives S P φ :=
  ⟨Included.global, fun h => included_of_axioms fun S φ ha =>
    (mem_closure B S φ).2 (h S ∅ φ (.extra φ (.inl ha)))⟩

theorem included_of_le (h : A ≤ B) : Included A B :=
  included_of_axioms (h.trans (closure.le_closure B))

def toDeductive : Axioms ⥤ Deductive where
  obj := Deductive.mk
  map f := homOfLE (included_of_le f.le)

/-- After erasure, a derivability inclusion determines the translation uniquely. -/
def erasedFamily : Deductive ⥤ Sys where
  obj D := WSys.erase.obj (system D.axioms)
  map f := Translation.ofLE fun x p hd =>
    Proof.nonempty_iff.mpr (f.le x p (Proof.nonempty_iff.mp hd))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem erase_proofFamily : proofFamily ⋙ WSys.erase = toDeductive ⋙ erasedFamily := rfl

/-- Existence of a closed replacement, with choice only in the existence direction. -/
theorem included_iff_replacement : Included A B ↔ Nonempty (Replacement A B) :=
  ⟨fun h => ⟨fun S φ ha => Classical.choice (Proof.nonempty_iff.mpr
    (h.global S ∅ φ (.extra φ (.inl ha))))⟩,
   fun ⟨r⟩ => included_of_axioms fun S φ ha => (mem_closure B S φ).2 (r S φ ha).derives⟩

theorem included_of_translation (t : WTranslation (proofs A) (proofs B))
    (ha : t.ax = id) (hc : t.c = id) : Included A B := by
  have h := map_judgments t
  rw [ha, hc] at h
  exact h

theorem included_iff_translation : Included A B ↔
    ∃ t : WTranslation (proofs A) (proofs B), t.ax = id ∧ t.c = id :=
  ⟨fun h => (included_iff_replacement.mp h).elim (fun r => ⟨r.translation, rfl, rfl⟩),
   fun ⟨t, ha, hc⟩ => included_of_translation t ha hc⟩

/-- Closure is left adjoint to the inclusion of deductively closed families. -/
theorem generated_le_iff (A : Axioms) (T : ClosedTheory) : generated A ≤ T ↔ A ≤ T.val :=
  closure.gi.gc A T

theorem included_iff_generated : Included A B ↔ generated A ≤ generated B :=
  included_iff_axioms.trans (generated_le_iff A (generated B)).symm

theorem generated_eq_iff : generated A = generated B ↔ Included A B ∧ Included B A := by
  rw [included_iff_generated, included_iff_generated, le_antisymm_iff]

@[simp] theorem generated_val (T : ClosedTheory) : generated T.val = T :=
  Subtype.ext T.2.closure_eq

/-- The complete lattice embeds *as an order* into the pointwise lattice of all judgments. -/
def judgmentEmbedding : ClosedTheory ↪o System Context Formula :=
  OrderEmbedding.ofMapLEIff (fun T => judgments T.val) fun T U => by
    change Included T.val U.val ↔ T ≤ U
    rw [included_iff_generated, generated_val, generated_val]

theorem judgmentEmbedding_generated (A : Axioms) : judgmentEmbedding (generated A) = judgments A :=
  le_antisymm (included_of_axioms le_rfl) (included_of_le (closure.le_closure A))

/-- An arbitrary meet intersects the theorem families at each signature. -/
theorem val_sInf (F : Set ClosedTheory) :
    (sInf F).val = sInf (Subtype.val '' F) := rfl

/-- An arbitrary join closes the pointwise union of theorem families. -/
theorem sSup_eq_generated (F : Set ClosedTheory) :
    sSup F = generated (sSup (Subtype.val '' F)) := rfl

theorem generated_sSup (F : Set Axioms) :
    generated (sSup F) = sSup (generated '' F) :=
  closure.gi.gc.l_sSup_eq_sSup_image

theorem generated_bot : generated ⊥ = ⊥ := closure.gi.gc.l_bot

end Silmaril.Logic.Isabelle.Derivation
