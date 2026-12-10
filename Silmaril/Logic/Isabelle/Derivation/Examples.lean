module

public import Silmaril.Logic.Isabelle.Derivation.Translation.Padding
public import Silmaril.Logic.Isabelle.Institution.Examples

@[expose] public section

/-! # Strict inclusion without raw inclusion, and different proofs of the same judgment -/

namespace Silmaril.Logic.Isabelle.Derivation.Examples

open CategoryTheory HOLLight Institution Isabelle.Pure
open Isabelle.Examples (initial truth truthOnly truthOnly_le)

universe u

/-- Replace the sole axiom by its padded form. -/
def paddedTruth : Axioms := instances (· = truth.val.pad)

def toTruth : Replacement paddedTruth truthOnly := by
  rintro S ⟨_, _⟩ rfl
  exact Proof.pad (.extra ⟨truth.val, HasType.truth⟩ rfl)

def fromTruth : Replacement truthOnly paddedTruth := by
  rintro S ⟨_, _⟩ rfl
  exact Proof.unpad (.extra (Sentence.pad ⟨truth.val, HasType.truth⟩) rfl)

theorem same_theory : generated paddedTruth = generated truthOnly :=
  generated_eq_iff.mpr
    ⟨included_iff_replacement.mpr ⟨toTruth⟩, included_iff_replacement.mpr ⟨fromTruth⟩⟩

theorem not_raw : ¬ paddedTruth ≤ HOL.axioms := by
  intro h
  have d : HOL.Rule truth.val.pad := h initial (show truth.pad ∈ paddedTruth.obj initial from rfl)
  cases d

/-- The identity on syntax acts by a derived proof in HOL. -/
def toHOL : Presented.mk.{u} paddedTruth ⟶ Presented.mk.{u} HOL.axioms :=
  toTruth.lift ≫ liftedFamily.map (homOfLE truthOnly_le)

/-- Check the image of an axiom leaf under a binder, down to the rule constructors. -/
example : toHOL.{0}.syn.map (.global initial ∅) (.all .bool truth.val.pad)
    (.allI (H := []) (A := .bool) trivial (by simp) (.reuse (.extra truth.pad rfl))) =
    Proof.allI (H := []) (A := .bool) trivial (by simp)
      (.reuse (Proof.pad (.extra truth (HOL.Rule.refl _ _)))) := rfl

/-- The same pair of presentations also admits a non-renaming translation. -/
def paddedToHOL : Presented.mk.{u} paddedTruth ⟶ Presented.mk.{u} HOL.axioms :=
  toHOL ≫ liftPadding HOL.axioms

theorem liftedFamily_not_full : ¬ liftedFamily.{u}.Full := by
  intro h
  obtain ⟨f, _⟩ := h.map_surjective (X := paddedTruth) (Y := HOL.axioms) toHOL
  exact not_raw f.le

theorem distinct : paddedToHOL.{u} ≠ toHOL :=
  fun h => Formula.noConfusion (congrArg (fun f => f.syn.c (.param 0)) h)

/-- A concrete weaker model accepts even Boolean falsity. -/
def accepting : Pure.Model.{u} initial := ⟨Model.standard, fun _ => True⟩

theorem accepts_truth : Discrete.mk accepting.{0} ∈ (Pure.room initial).modelsOf (truthOnly.obj initial) := by
  rintro ⟨_, _⟩ rfl ρ ν π
  obtain ⟨b, hb⟩ := HasType.truth.eval_exists accepting.object ρ ν BoundEnv.empty
  exact ⟨b, hb, trivial⟩

theorem no_reverse : ¬ Included HOL.axioms truthOnly := by
  intro h
  have e := (HOL.models_iff accepting).mp (h.models initial accepts_truth)
  exact Carrier.not_truth_falsity (e ▸ (show accepting.{0}.judge Carrier.falsity from trivial))

theorem strict : generated paddedTruth < generated HOL.axioms := by
  rw [same_theory, lt_iff_le_not_ge, ← included_iff_generated, ← included_iff_generated]
  exact ⟨included_of_le truthOnly_le, no_reverse⟩

/-- The smaller theory already proves something the empty extension cannot. -/
theorem nontrivial : ⊥ < generated paddedTruth := by
  rw [same_theory, ← generated_bot, lt_iff_le_not_ge, ← included_iff_generated, ← included_iff_generated]
  exact ⟨included_of_le bot_le, fun h =>
    Isabelle.Examples.pure_not_derives_truth (h.global initial ∅ truth (.extra truth (.inl rfl)))⟩

theorem raw_meet_empty : paddedTruth ⊓ truthOnly = ⊥ := by
  apply bot_unique
  rintro S φ ⟨hp, ht⟩
  exact Formula.noConfusion ((show φ.val = truth.val.pad from hp).symm.trans ht)

/-- Deductive generation need not preserve raw intersections. -/
theorem generated_meet_lt :
    generated (paddedTruth ⊓ truthOnly) < generated paddedTruth ⊓ generated truthOnly := by
  rw [raw_meet_empty, generated_bot, ← same_theory, inf_idem]
  exact nontrivial

/-- Even on identical syntax and models, a proof translation can insert a rule. -/
def reuseTruth : Replacement truthOnly truthOnly := fun _ φ h => .reuse (.extra φ h)

theorem reuse_ne_id : reuseTruth.lift.{u} ≠ 𝟙 (Presented.mk truthOnly) := by
  intro h
  have m := eq_of_heq (Consequence.WTranslation.mk.inj (congrArg Presented.Hom.syn h)).2.2
  cases congrFun (congrFun (congrFun m (.global initial ∅)) truth.val) (.extra truth rfl)

/-- A proof translation need not have a reduct. This one proves a tautology from
the formation evidence of its input and sends every global premise to a tautology. -/
def selfImp : Consequence.WTranslation (proofs ⊥) (proofs ⊥) where
  ax x := { x with premises := (fun φ : Sentence x.sig =>
    ⟨.imp φ.val φ.val, φ.property, φ.property⟩) '' x.premises }
  c p := .imp p p
  map _ _ d := .impI d.derives.wellFormed (.hyp d.derives.wellFormed (.head _))

def parameter : Sentence initial := ⟨.param 0, trivial⟩

theorem rejects_param (M : Pure.Model.{u} initial) : ¬ Valid M parameter :=
  fun h => h (fun _ => Carrier.unit)
    (fun _ B => Classical.choice (B.denote _ _).property) (fun _ => False)

/-- The satisfaction law alone precludes any such corridor to an inhabited room. -/
theorem no_selfImp_corridor {T : Metatheory.HolSig}
    (c : (rooms.{u} ⊥).obj initial ⟶ (rooms.{u} ⊥).obj T) (M : ((rooms.{u} ⊥).obj T).Mod) :
    (c.sen parameter).val ≠ selfImp.c parameter.val := by
  intro h
  apply rejects_param (c.mod.obj M).obj.as ((c.sat M parameter).mp ?_)
  exact fun ρ ν π => h.symm ▸ (show Holds M.obj.as ρ ν π BoundEnv.empty (selfImp.c parameter.val) from id)

theorem no_selfImp_lift (f : Presented.mk.{u} ⊥ ⟶ Presented.mk.{u} ⊥) : f.syn ≠ selfImp := by
  intro h
  have e : initial = f.sem.Φ.obj initial := congrArg Context.sig (h ▸ f.context_eq initial ∅)
  exact no_selfImp_corridor (f.sem.ρ.app initial)
    (e ▸ AxiomFamily.model Pure.inst.{u} ⊥ initial (Discrete.mk accepting) (fun _ hx => hx.elim))
    (h ▸ (f.formula_eq initial parameter).symm)

end Silmaril.Logic.Isabelle.Derivation.Examples
