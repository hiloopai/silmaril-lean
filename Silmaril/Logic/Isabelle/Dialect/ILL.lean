module

public import Silmaril.Logic.Isabelle.Dialect.Thms
public import Silmaril.Logic.Isabelle.Logics.ILL.Thms

@[expose] public section

/-! # Restoring the released ILL context rule changes consequence -/

namespace Silmaril.Logic.Isabelle.Dialect.ILL

open CategoryTheory Institution Logics

universe u

abbrev restricted := sig Logics.ILL.Restricted.axioms Ground.signature
abbrev literal := sig Logics.ILL.axioms Ground.signature

/-- Add context4b at the shared judgment vocabulary. -/
def inclusion : restricted ⟶ literal := extend Logics.ILL.Restricted.axioms_lt.le le_rfl

/-- The encoded object sequent with empty antecedent and additive zero as conclusion. -/
def zero := Logics.ILL.sentence (.seq [] .zero)

theorem proof_mono (Γ : Set (Pure.Sentence Ground.signature)) :
    (pi.I.obj restricted).closure Γ ⊆ (pi.I.obj literal).closure Γ :=
  fun _ d => (pi.I.obj literal).mono (Set.image_id Γ).le ((pi.I.map inclusion).map_derives d)

theorem entails_mono {Γ : Set (Pure.Sentence Ground.signature)} {φ : Pure.Sentence Ground.signature}
    (h : (inst.{u}.I.obj restricted).Entails Γ φ) : (inst.{u}.I.obj literal).Entails Γ φ :=
  AxiomFamily.entails_mono Pure.inst.{u} Ground.signature Logics.ILL.Restricted.axioms_lt.le h

theorem proof_separation :
    zero ∈ (pi.I.obj literal).closure ∅ ∧ zero ∉ (pi.I.obj restricted).closure ∅ :=
  ⟨Logics.ILL.pure_sequent [] .zero, Logics.ILL.Restricted.pure_not_zero⟩

theorem proof_not_conservative : ¬ (pi.I.map inclusion).Conservative :=
  fun h => proof_separation.2 (h ∅ zero
    ((pi.I.obj literal).mono (Set.empty_subset _) proof_separation.1))

/-- Expand the truth set of a native resource interpretation in the restricted room. -/
noncomputable def resource (m : Logics.ILL.Model) : (inst.{u}.I.obj restricted).Mod :=
  Ground.expand Logics.ILL.restricted Logics.ILL.code (Ground.theoryOf Logics.ILL.locallySound m)

theorem resource_rejects (m : Logics.ILL.Model) :
    ¬ (inst.{u}.I.obj restricted).Sat (resource m) zero :=
  fun h => Logics.ILL.no_resource_model m
    ((Ground.concrete_iff Logics.ILL.code Logics.ILL.locallySound m (.seq [] .zero)).mp h)

theorem model_separation :
    (inst.{u}.I.obj literal).Entails ∅ zero ∧ ¬ (inst.{u}.I.obj restricted).Entails ∅ zero :=
  ⟨sound literal ∅ zero proof_separation.1,
   fun h => resource_rejects Logics.ILL.tokens (h (resource Logics.ILL.tokens) (fun _ hp => hp.elim))⟩

theorem semantic_not_conservative : ¬ (Room.semanticFunctor.map (inst.{u}.I.map inclusion)).Conservative :=
  fun h => model_separation.2 (h ∅ zero (fun M _ => model_separation.1 M (fun _ hp => hp.elim)))

/-- Literal validity is nonvacuous. A closed theory of the released rules has an expansion. -/
theorem literal_inhabited : Nonempty (inst.{u}.I.obj literal).Mod :=
  ⟨Ground.expand Logics.ILL.system Logics.ILL.code (Ground.theoryOf Logics.ILL.invariant_sound (.atom 0))⟩

/-- No such resource expansion is a reduct along the dialect change. -/
theorem resource_outside_range (m : Logics.ILL.Model) :
    resource m ∉ Set.range (inst.{u}.I.map inclusion).mod.obj :=
  fun ⟨M, e⟩ => resource_rejects m (e ▸ ((inst.{u}.I.map inclusion).sat M zero).mp
    (model_separation.1 M (fun _ hp => hp.elim)))

theorem not_modelExpansive : ¬ (inst.{u}.I.map inclusion).ModelExpansive :=
  fun h => resource_outside_range Logics.ILL.tokens (h (resource Logics.ILL.tokens))

/-- The same separation at a single model-labelled signature. -/
theorem requirement_separation :
    (modelInst.{u}.I.obj Ground.signature).Entails (assuming Logics.ILL.axioms ∅) (.inl zero) ∧
    ¬ (modelInst.{u}.I.obj Ground.signature).Entails (assuming Logics.ILL.Restricted.axioms ∅) (.inl zero) :=
  ⟨(assuming_iff _ _ _ _).mpr model_separation.1,
   fun h => model_separation.2 ((assuming_iff _ _ _ _).mp h)⟩

end Silmaril.Logic.Isabelle.Dialect.ILL
