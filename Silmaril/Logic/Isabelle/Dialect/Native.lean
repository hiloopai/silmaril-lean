module

public import Silmaril.Logic.Isabelle.Dialect.Thms
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms

@[expose] public section

/-! # Comparing native logics with both Isabelle/X institutions -/

namespace Silmaril.Logic.Isabelle.Dialect

open CategoryTheory Institution Logics
open Institution.Metatheory (HolSig)
open Silmaril.Consequence (DerivationSystem)

universe u v w

variable {N : Inst.{v, w, 0, u + 1, u + 1}} {A : Axioms}

/-- Compose any comparison with a fixed Isabelle/X first with the component
embedding and then with the theory requiring X. -/
def viaDialect (f : Inst.CoHom N (family.{u}.obj A)) :
    Inst.SimpleTheoroidalCoHom N modelInst.{u} :=
  (f.comp (fixed A).toInstCoHom).comp encode

theorem viaDialect_modelExpansive (f : Inst.CoHom N (family.{u}.obj A))
    (h : f.ModelExpansive) : (viaDialect f).ModelExpansive :=
  (h.comp (IndexedCoInst.ι_modelExpansive family A)).comp encode_modelExpansive

/-- The translated HOL sequent keeps its hypotheses local to one valuation. -/
theorem hol_iff {S : HolSig} (Γ : Set (Metatheory.HOL.Seq S)) (s : Metatheory.HOL.Seq S) :
    (Metatheory.HOL.room.{u} S).Entails Γ s ↔
      (modelInst.{u}.I.obj S).Entails (assuming Logics.HOL.axioms (Isabelle.HOL.translate '' Γ))
        (.inl (Isabelle.HOL.translate s)) :=
  (Logics.HOL.entails_iff Γ s).trans (assuming_iff _ _ _ _).symm

variable {J K : Type} (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : Set J) (j : J)

/-- Exact on encoded judgments, even for infinite sets of external premises. -/
theorem ground_proof_iff :
    (Ground.nativeER D).Derives Γ j ↔
      Ground.sentence code j ∈
        (pi.I.obj (sig (Ground.axioms D code) Ground.signature)).closure (Ground.sentence code '' Γ) :=
  Ground.derives_set_iff D code Γ j

theorem ground_model_iff :
    (Ground.nativeER D).Derives Γ j ↔
      (modelInst.{u}.I.obj Ground.signature).Entails
        (assuming (Ground.axioms D code) (Ground.sentence code '' Γ)) (.inl (Ground.sentence code j)) :=
  (Ground.entails_iff D code Γ j).trans (assuming_iff _ _ _ _).symm

/-- A code-preserving rule translation and a vocabulary extension form one arrow. -/
def groundChange {E : DerivationSystem K} (e : K ↪ ℕ) (h : D.Hom E)
    (he : ∀ j, e (h.f j) = code j) {T : HolSig} (k : Ground.signature ≤ T) :
    sig (Ground.axioms D code) Ground.signature ⟶ sig (Ground.axioms E e) T :=
  extend (Ground.axioms_le h he) k

theorem groundChange_sen {E : DerivationSystem K} (e : K ↪ ℕ) (h : D.Hom E)
    (he : ∀ j, e (h.f j) = code j) {T : HolSig} (k : Ground.signature ≤ T) :
    (pi.I.map (groundChange D code e h he k)).sen (Ground.sentence code j) =
      (Ground.sentence e (h.f j)).map k := by
  change (Ground.sentence code j).map k = _
  exact congrArg (Pure.Sentence.map k) (Subtype.ext (by simp only [Ground.sentence, he]))

end Silmaril.Logic.Isabelle.Dialect
