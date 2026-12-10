module

public import Silmaril.Logic.Isabelle.Institution.Defs
import Silmaril.Proofs.Logic.Isabelle.Institution.Initiality
import Silmaril.Proofs.Logic.Isabelle.Institution.Models
import Silmaril.Proofs.Logic.Isabelle.Institution.Sequents

@[expose] public section

/-! # Relative initiality and the HOL sequent translation

See `docs/projects/logic/isabelle-institutions.md` for examples and the scope of soundness. -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory Limits Institution HOLLight
open Institution.Metatheory (HolSig)

universe u

/-- Initial in the category of syntactic axiom inclusions. -/
def pureInitial : IsInitial (⊥ : Axioms) := AxiomFamily.emptyInitial Pure.inst.{0}

/-- Institutions under Pure, with the chosen base comorphism as part of each object. -/
abbrev relativeFamily : Axioms ⥤ Under pure.{u} := AxiomFamily.relativeFamily Pure.inst.{u}

noncomputable def pureInitialUnder : IsInitial (relativeFamily.{u}.obj ⊥) :=
  AxiomFamily.relativeInitial Pure.inst

/-- Without the commuting-triangle requirement there are different comorphisms
even from Pure to the same HOL extension. -/
theorem other_comorphism : ∃ f : pure.{u} ⟶ HOL.inst.{u}, f ≠ HOL.fromPure :=
  Proofs.Logic.Isabelle.Institution.other_comorphism

theorem pure_not_initial : ¬ Nonempty (IsInitial pure.{u}) := by
  rintro ⟨h⟩
  obtain ⟨f, hf⟩ := other_comorphism.{u}
  exact hf (h.hom_ext f HOL.fromPure)

/-- Each proof system is sound in its own restricted rooms. -/
theorem logic_sound (A : Axioms) : (logic.{u} A).Sound := by
  intro S Γ φ d
  apply (AxiomFamily.entails_iff Pure.inst.{u} S A Γ φ).mpr
  exact fun M hm ρ ν π => Pure.Derives.sound d M.as hm ρ ν π BoundEnv.empty (by simp)

/-- The family comorphism preserves syntactic deduction, too. -/
def inclusion {A B : Axioms} (h : A ≤ B) :
    Metatheory.LogicalSystem.CoHom (logic.{u} A) (logic.{u} B) where
  Φ := 𝟭 _
  ρ := (AxiomFamily.comorphism Pure.inst.{u} h).ρ
  map_derives S _ _ d := Pure.Derives.map_cut d (le_refl S) fun φ hm =>
    .extra φ (hm.imp (fun ha => h S ha) (fun hg => ⟨φ, hg, rfl⟩))

theorem inclusion_toInstCoHom {A B : Axioms} (h : A ≤ B) :
    (inclusion.{u} h).toInstCoHom = family.{u}.map (homOfLE h) := rfl

namespace HOL

variable {S : HolSig}

/-- All standard HOL models extend to models of the four schemas. -/
theorem expand_models (M : HOLLight.Model.{u} S.sig) :
    Discrete.mk (expand M) ∈ (Pure.room S).modelsOf (axioms.obj S) :=
  Proofs.Logic.Isabelle.Institution.expand_models M

/-- These two closed rule instances determine the judgment on the Boolean carrier. -/
theorem judge_eq_truth_of_tests (M : Pure.Model.{u} S)
    (ht : Pure.Valid M (truthTest S)) (hr : Pure.Valid M (reflectionTest S)) :
    M.judge = Carrier.Truth :=
  Proofs.Logic.Isabelle.Institution.judge_eq_truth_of_tests M ht hr

/-- Exact characterization, including necessity. -/
theorem models_iff (M : Pure.Model.{u} S) :
    Discrete.mk M ∈ (Pure.room S).modelsOf (axioms.obj S) ↔ M.judge = Carrier.Truth :=
  ⟨Proofs.Logic.Isabelle.Institution.judge_eq_truth M, by
    rcases M with ⟨m, j⟩
    rintro rfl
    exact expand_models m⟩

/-- Package the expansion in the full subcategory of theory models. -/
def model (M : HOLLight.Model.{u} S.sig) : ((rooms.{u} axioms).obj S).Mod :=
  AxiomFamily.model Pure.inst.{u} axioms S (Discrete.mk (expand M)) (expand_models M)

theorem chain_wellFormed (qs : List Tm) {p : Tm} (hp : HasType S.sig [] p .bool)
    (hq : ∀ q ∈ qs, HasType S.sig [] q .bool) : (chain qs p).WellFormed S [] :=
  Proofs.Logic.Isabelle.Institution.chain_wellFormed qs hp hq

/-- Curry the finite set of local hypotheses in a chosen order. -/
noncomputable def translate (s : Metatheory.HOL.Seq S) : Pure.Sentence S :=
  ⟨chain s.hyps.toList s.concl,
    chain_wellFormed _ s.typing
      (fun q hq => s.typedHyps q (Finset.mem_toList.mp hq))⟩

theorem translate_valid (M : Pure.Model.{u} S) (hj : M.judge = Carrier.Truth)
    (s : Metatheory.HOL.Seq S) :
    Pure.Valid M (translate s) ↔ HOLLight.Entails M.object s.hyps s.concl :=
  Proofs.Logic.Isabelle.Institution.sequent_valid M hj s

/-- From the existing HOL sequent room to the presented Isabelle/HOL fragment.
A model reduct forgets the judgment and its axiom proofs. -/
noncomputable def sequentCorridor (S : HolSig) :
    Metatheory.HOL.room.{u} S ⟶ (rooms.{u} axioms).obj S where
  sen := translate
  mod := AxiomFamily.forget Pure.inst.{u} S axioms ⋙
    Discrete.functor fun (M : Pure.Model.{u} S) => Discrete.mk M.object
  sat M s := translate_valid M.obj.as
    ((models_iff M.obj.as).mp (AxiomFamily.models_axioms Pure.inst.{u} S M)) s

/-- Naturality in object signature extensions. -/
noncomputable def sequentTranslation : Metatheory.HOL.inst.{u} ⟶ rooms.{u} axioms where
  app := sequentCorridor
  naturality _ _ _ := Room.hom_ext rfl (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)

/-- The translation uses the identity signature functor. -/
noncomputable def fromHOL :
    Inst.CoHom Metatheory.HOL.logic.{u}.toInst inst.{u} :=
  ⟨𝟭 _, sequentTranslation⟩

theorem modelExpansive (S : HolSig) : Corridor.ModelExpansive (sequentCorridor.{u} S) :=
  fun M => ⟨model M.as, rfl⟩

/-- The translation both preserves and reflects semantic consequence of HOL sequents. -/
theorem entails_iff (Γ : Set (Metatheory.HOL.Seq S)) (s : Metatheory.HOL.Seq S) :
    (Metatheory.HOL.room.{u} S).Entails Γ s ↔
      ((rooms.{u} axioms).obj S).Entails (translate '' Γ) (translate s) :=
  (sequentCorridor S).entails_map_iff (modelExpansive S) Γ s

/-- Transfer soundness of the existing HOL Light derivability relation. -/
theorem derivable_sound {Γ : Set (Metatheory.HOL.Seq S)} {s : Metatheory.HOL.Seq S}
    (d : Metatheory.HOL.Derivable S Γ s) :
    ((rooms.{u} axioms).obj S).Entails (translate '' Γ) (translate s) :=
  (entails_iff Γ s).mp (Metatheory.HOL.logic_sound S Γ s d)

end HOL
end Silmaril.Logic.Isabelle
