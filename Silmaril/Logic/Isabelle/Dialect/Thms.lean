module

public import Silmaril.Logic.Isabelle.Dialect.Trees
public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Comparison.Thms

@[expose] public section

/-! # Changing Isabelle dialects and recovering them from models -/

namespace Silmaril.Logic.Isabelle.Dialect

open CategoryTheory Institution Derivation
open Institution.Metatheory (HolSig)

universe u

variable {A B C : Axioms} {S T U : HolSig}

theorem raw_institutions : raw.{u}.institutions = family.{u} := rfl

theorem deductive_institutions : deductive.{u}.institutions = deductiveFamily.{u} := rfl

theorem translated_institutions : translated.{u}.institutions = Presented.toInstitutions.{u} := rfl

theorem raw_piFamily : raw.{u}.piFamily = liftedFamily.{u} ⋙ translated.{u}.piFamily := rfl

/-- Reindexing the same deduction diagram by paths gives the Hets diagram on rooms. -/
theorem graph_institutions :
    (raw.{u}.reindex (IndexedCoInst.pathComparison family.{u})).institutions = graph.{u}.indexed :=
  (IndexedCoInst.indexed_toLogicGraph family.{u}).symm

theorem hom_iff : Nonempty (sig A S ⟶ sig B T) ↔ A ≤ B ∧ S ≤ T :=
  ⟨fun ⟨f⟩ => ⟨f.base.le, (show S ⟶ T from f.fiber).le⟩, fun ⟨h, k⟩ => ⟨extend h k⟩⟩

theorem extend_id : extend (le_refl A) (le_refl S) = 𝟙 (sig A S) := rfl

theorem extend_comp (h : A ≤ B) (h' : B ≤ C) (k : S ≤ T) (k' : T ≤ U) :
    extend h k ≫ extend h' k' = extend (h.trans h') (k.trans k') := rfl

theorem extend_sen (h : A ≤ B) (k : S ≤ T) :
    (inst.{u}.I.map (extend h k)).sen = Pure.Sentence.map k := rfl

/-- Forgetting the axiom certificates commutes with the entire model functor. -/
theorem extend_forget (h : A ≤ B) (k : S ≤ T) :
    (inst.{u}.I.map (extend h k)).mod ⋙ AxiomFamily.forget Pure.inst.{u} S A =
      AxiomFamily.forget Pure.inst.{u} T B ⋙ (Pure.corridor k).mod := by
  change ((IndexedCoInst.flat family.{u}).map (extend h k)).mod ⋙ _ = _
  erw [AxiomFamily.flat_map Pure.inst.{u} (extend h k)]
  rfl

theorem satisfaction (h : A ≤ B) (k : S ≤ T) (M : ((rooms.{u} B).obj T).Mod)
    (φ : Pure.Sentence S) :
    ((rooms B).obj T).Sat M (φ.map k) ↔
      ((rooms A).obj S).Sat ((inst.I.map (extend h k)).mod.obj M) φ :=
  (inst.{u}.I.map (extend h k)).sat M φ

theorem fixed_rooms (A : Axioms) : (fixed.{u} A).Φ ⋙ inst.I = rooms.{u} A :=
  raw.{u}.restrict_rooms A

theorem fixed_deduction (A : Axioms) :
    (fixed.{u} A).Φ ⋙ pi.I = (Isabelle.logic.{u} A).entailmentSystem :=
  raw.{u}.restrict_deduction A

theorem deductive_hom_iff :
    Nonempty (deductiveSig A S ⟶ deductiveSig B T) ↔ generated A ≤ generated B ∧ S ≤ T :=
  ⟨fun ⟨f⟩ => ⟨included_iff_generated.mp f.base.le, (show S ⟶ T from f.fiber).le⟩,
   fun ⟨h, k⟩ => ⟨includeDerived (included_iff_generated.mpr h) k⟩⟩

theorem deductive_sound : deductive.{u}.flat.Sound :=
  deductive.sound_iff.mpr fun D => logic_sound D.axioms

theorem translated_sound : translated.{u}.flat.Sound :=
  translated.sound_iff.mpr fun D => logic_sound D.axioms

theorem sound : logic.{u}.Sound := raw.sound_iff.mpr logic_sound

/-- The same proof π-institution maps naturally to standard consequence in each universe. -/
def comparison : pi ⟶ semanticPiFunctor.obj inst.{u} := logic.{u}.soundComparison sound

theorem encode_modelExpansive : encode.{u}.ModelExpansive :=
  AxiomFamily.Labelled.fromTotal_modelExpansive Pure.inst.{u}

variable (A : Axioms) (S : HolSig) (Γ : Set (Pure.Sentence S)) (φ : Pure.Sentence S)

/-- Closure in the π-institution is witnessed by a global Pure proof tree. -/
theorem proof_iff : φ ∈ (pi.I.obj (sig A S)).closure Γ ↔
    Nonempty (Proof (A.obj S) Γ [] [] φ.val) :=
  Proof.nonempty_iff.symm

/-- Preservation of actual proof consequence on the larger, deductive category. -/
theorem proof_of_included (h : Included A B) (k : S ≤ T)
    (d : φ ∈ (pi.I.obj (sig A S)).closure Γ) :
    φ.map k ∈ (pi.I.obj (sig B T)).closure (Pure.Sentence.map k '' Γ) :=
  deductive.{0}.flat.map_derives (includeDerived h k) d

theorem proof_theorems : φ ∈ (pi.I.obj (sig A S)).closure ∅ ↔ φ ∈ (generated A).val.obj S :=
  (mem_closure A S φ).symm

/-- At an ordinary signature, base consequence is all that survives unconditionally. -/
theorem ordinary_iff :
    (modelInst.{u}.I.obj S).Entails (Sum.inl '' Γ) (.inl φ) ↔ (Pure.room.{u} S).Entails Γ φ :=
  AxiomFamily.Labelled.ordinary_iff Pure.inst.{u} Γ φ

/-- One lower bound suffices to borrow standard consequence in both directions. -/
theorem assuming_iff :
    (modelInst.{u}.I.obj S).Entails (assuming A Γ) (.inl φ) ↔
      (inst.{u}.I.obj (sig A S)).Entails Γ φ :=
  AxiomFamily.Labelled.entails_iff Pure.inst.{u} A Γ φ

theorem assuming_sound (d : φ ∈ (pi.I.obj (sig A S)).closure Γ) :
    (modelInst.{u}.I.obj S).Entails (assuming A Γ) (.inl φ) :=
  (assuming_iff A S Γ φ).mpr (sound (sig A S) Γ φ d)

/-- The semantic image in the existing Galois insertion. -/
theorem model_theorems :
    (modelInst.{u}.I.obj S).Entails (assuming A ∅) (.inl φ) ↔
      φ ∈ (SemanticTheory.ofDeductive.{u} (generated A)).val.obj S := by
  rw [SemanticTheory.ofDeductive_generated]
  exact (assuming_iff A S ∅ φ).trans (AxiomFamily.entails_empty_iff Pure.inst.{u} S A φ)

/-- Derived inclusion suffices for ordinary conclusions under requirements,
even though the requirements themselves test raw declarations. -/
theorem assuming_of_included (h : Included A B) (k : S ≤ T)
    (d : (modelInst.{u}.I.obj S).Entails (assuming A Γ) (.inl φ)) :
    (modelInst.{u}.I.obj T).Entails (assuming B (Pure.Sentence.map k '' Γ)) (.inl (φ.map k)) :=
  (assuming_iff B T _ _).mpr
    ((deductive.{u}.flat.I.map (includeDerived h k)).entails_map ((assuming_iff A S Γ φ).mp d))

end Silmaril.Logic.Isabelle.Dialect
