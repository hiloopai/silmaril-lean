module

public import Silmaril.Logic.Isabelle.Dialect.Native
public import Silmaril.Logic.Isabelle.Derivation.Examples
public import Silmaril.Logic.Isabelle.Derivation.Lattice.Examples
public import Silmaril.Logic.Isabelle.Logics.IFOL.Thms
public import Silmaril.Logic.Isabelle.Logics.ZF.Thms

@[expose] public section

/-! # What a dialect declares, proves and validates -/

namespace Silmaril.Logic.Isabelle.Dialect.Examples

open CategoryTheory Institution Derivation
open Institution.Metatheory (HolSig)
open Isabelle.Examples (initial truth standard rejecting rejects_truth truthOnly)
open Derivation.Examples (conditionalTruth paddedTruth)

universe u

/-- Changing only the dialect gives back the existing Pure-to-HOL corridor. -/
theorem pure_to_hol (S : HolSig) :
    inst.{u}.I.map (extend (bot_le : ⊥ ≤ HOL.axioms) (le_refl S)) = HOL.fromPure.{u}.ρ.app S :=
  IndexedCoInst.flat_map_lift family.{u} (homOfLE bot_le) S

/-- Change both the rule set and the constant table in one step. -/
def larger : sig HOL.axioms initial ⟶ sig HOL.Native.theory Logics.Ground.signature :=
  extend HOL.Native.includes ⟨List.nil_prefix, List.nil_prefix⟩

example : (pi.I.map larger).sen truth = HOL.truthTest Logics.Ground.signature := rfl

theorem hol_strict :
    truth ∈ (pi.I.obj (sig HOL.axioms initial)).closure ∅ ∧
    truth ∉ (pi.I.obj (sig ⊥ initial)).closure ∅ :=
  ⟨Isabelle.Examples.hol_derives_truth.{0}, Isabelle.Examples.pure_not_derives_truth⟩

theorem hol_required :
    (modelInst.{u}.I.obj initial).Entails (assuming HOL.axioms ∅) (.inl truth) :=
  assuming_sound _ _ _ _ hol_strict.1

theorem truth_not_unconditional :
    ¬ (modelInst.{0}.I.obj initial).Entails ∅ (.inl truth) :=
  fun h => rejects_truth (h ⟨(Discrete.mk ⊥, Discrete.mk rejecting), fun _ hp => hp.elim⟩
    (fun _ hp => hp.elim))

/-- The same judgment interpretation admits two labels. -/
def withHOL : (modelInst.{u}.I.obj initial).Mod :=
  (AxiomFamily.Labelled.tag Pure.inst.{u} initial HOL.axioms).obj standard

def withPure : (modelInst.{u}.I.obj initial).Mod :=
  ⟨(Discrete.mk ⊥, standard.{u}.obj), fun _ hp => hp.elim⟩

theorem same_ordinary (φ : Pure.Sentence initial) :
    (modelInst.{u}.I.obj initial).Sat withHOL (.inl φ) ↔
      (modelInst.{u}.I.obj initial).Sat withPure (.inl φ) := Iff.rfl

def declaresTruth := AxiomFamily.Labelled.declared Pure.inst.{0} initial initial truth

theorem different_declarations :
    (modelInst.{u}.I.obj initial).Sat withHOL declaresTruth ∧
      ¬ (modelInst.{u}.I.obj initial).Sat withPure declaresTruth :=
  ⟨(AxiomFamily.Labelled.sat_declared Pure.inst.{u} withHOL truth).mpr (HOL.Rule.refl _ _),
   fun h => (AxiomFamily.Labelled.sat_declared Pure.inst.{u} withPure truth).mp h⟩

/-- HOL proves padded truth but need not declare it. -/
theorem derived_not_declared :
    Nonempty (deductiveSig paddedTruth initial ⟶ deductiveSig HOL.axioms initial) ∧
      ¬ (modelInst.{u}.I.obj initial).Entails (assuming HOL.axioms ∅) (.inr paddedTruth) :=
  ⟨deductive_hom_iff.mpr ⟨Derivation.Examples.strict.le, le_rfl⟩, fun h =>
    Derivation.Examples.not_raw ((AxiomFamily.Labelled.entails_query_iff Pure.inst.{u}
      HOL.axioms paddedTruth ∅ ⟨standard, fun _ hp => hp.elim⟩).mp h)⟩

/-- The larger category also changes syntax by an actual proof translation. -/
example : (translated.{0}.flat.entailmentSystem.map
    (IndexedCoInst.lift Presented.toInstitutions (liftPadding HOL.axioms) initial)).sen truth =
      truth.pad := rfl

/-- In every standard model universe, the truth of a free parameter can be
varied independently. Pure proofs in this fragment cannot instantiate it. -/
theorem semantic_not_provable :
    (modelInst.{u}.I.obj initial).Entails (assuming conditionalTruth ∅) (.inl truth) ∧
      truth ∉ (pi.I.obj (sig conditionalTruth initial)).closure ∅ :=
  ⟨(assuming_iff _ _ _ _).mpr fun M _ =>
    (Derivation.Examples.conditional_models initial ▸ AxiomFamily.models_axioms Pure.inst.{u} initial M)
      truth rfl, Derivation.Examples.conditional_not_derives⟩

theorem incomplete : ¬ logic.{u}.Complete :=
  fun h => Derivation.Examples.conditional_incomplete ((raw.complete_iff.mp h) conditionalTruth)

open Logics

/-- Follow the native rule inclusions IFOL → FOL → ZF while adding vocabulary. -/
def viaFOL {T : HolSig} (k : Ground.signature ≤ T) :
    sig IFOL.axioms Ground.signature ⟶ sig ZF.axioms T :=
  extend IFOL.axioms_le_fol le_rfl ≫ extend ZF.fol_le_axioms k

theorem ifol_to_zf {T : HolSig} (k : Ground.signature ≤ T)
    {Γ : List FOL.Seq} {j : FOL.Seq} (d : IFOL.system.derives Γ j) :
    (modelInst.{u}.I.obj T).Entails
      (assuming ZF.axioms (Pure.Sentence.map k '' (FOL.sentence '' {p | p ∈ Γ})))
      (.inl ((FOL.sentence j).map k)) :=
  assuming_sound _ _ _ _ ((pi.I.map (viaFOL k)).map_derives ((IFOL.derives_iff Γ j).mp d))

end Silmaril.Logic.Isabelle.Dialect.Examples
