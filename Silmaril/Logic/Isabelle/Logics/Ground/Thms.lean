module

public import Silmaril.Logic.Isabelle.Logics.Ground.Defs
public import Silmaril.Logic.Isabelle.Logics.Image.Defs
public import Silmaril.Logic.Institution.Borrowing
public import Silmaril.Logic.Institution.AxiomFamily.Lattice.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.Ground.Interpretation
import Silmaril.Proofs.Logic.Isabelle.Logics.Ground.Rules

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.Ground

open CategoryTheory Institution Silmaril.Consequence
open Institution.Metatheory (HolSig)

universe u

variable {J K : Type} {S T : HolSig} {D : DerivationSystem J} {E : DerivationSystem K}

theorem clause_mem (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) (k : S ≤ T) :
    Pure.Sentence.map k (clause a ps j) ∈ (rules D a).obj T :=
  ⟨k, r, ps, j, h, rfl⟩

theorem rules_ne_bot (a : J → Pure.Sentence S) {r ps j} (h : D.Instance r ps j) :
    rules D a ≠ ⊥ :=
  fun e => (show clause a ps j ∈ (⊥ : Axioms).obj S from e ▸ clause_mem a h le_rfl)

theorem clause_map (b : K → Pure.Sentence S) (f : J → K) (ps : List J) (j : J) :
    clause b (ps.map f) (f j) = clause (b ∘ f) ps j := by
  induction ps with
  | nil => rfl
  | cons p _ ih => simp only [List.map_cons, clause, ih, Function.comp_apply]

/-- Discharge the leaves of a native derivation as Pure local assumptions. -/
theorem derive_clause {a : J → Pure.Sentence S} {ps : List J} {j : J} (h : D.derives ps j) :
    (logic.{0} (rules D a)).Derives S ∅ (clause a ps j) :=
  Proofs.Logic.Isabelle.Logics.Ground.derive_clause h

theorem instance_derives {r ps j} (h : D.Instance r ps j) : D.derives ps j :=
  Proofs.Logic.Isabelle.Logics.Ground.instance_derives h

/-- A native rule translation commuting with the encoding gives raw inclusion. -/
theorem rules_le (h : D.Hom E) {a : J → Pure.Sentence S} {b : K → Pure.Sentence S}
    (e : b ∘ h.f = a) : rules D a ≤ rules E b := by
  rintro U φ ⟨k, r, ps, j, hr, he⟩
  exact ⟨k, h.rule r, ps.map h.f, h.f j, h.map_instance r ps j hr,
    by rwa [clause_map, e]⟩

theorem axioms_le (h : D.Hom E) {a : J ↪ ℕ} {b : K ↪ ℕ} (e : ∀ j, b (h.f j) = a j) :
    axioms D a ≤ axioms E b :=
  rules_le h (funext fun j => Subtype.ext (by simp only [Function.comp_apply, sentence, e j]))

/-- Every set of judgments has a pointwise interpretation under every valuation. -/
theorem realizes (code : J ↪ ℕ) (X : Set J) :
    Realizes (interpretationOf.{u} code X) (sentence code) X :=
  Proofs.Logic.Isabelle.Logics.Ground.realizes code X

variable {a : J → Pure.Sentence S} {M : Pure.Model.{u} S}

theorem Realizes.valid_iff {X : Set J} (h : Realizes M a X) (j : J) :
    Pure.Valid M (a j) ↔ j ∈ X :=
  ⟨fun v => (h j (fun _ => HOLLight.Carrier.unit)
    (fun _ A => Classical.choice (A.denote _ _).property) (fun _ => False)).mp (v _ _ _),
    fun hj ρ ν π => (h j ρ ν π).mpr hj⟩

theorem sentence_injective (code : J ↪ ℕ) : Function.Injective (sentence code) := by
  intro p q e
  have h := realizes.{0} code {q}
  exact (h.valid_iff p).mp (e.symm ▸ (h.valid_iff q).mpr rfl)

/-- Axiom introduction and repeated implication elimination simulate each native step. -/
theorem map_derives {Γ : Set J} {j : J} (h : (nativeER D).Derives Γ j) :
    (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) :=
  Proofs.Logic.Isabelle.Logics.Ground.map_derives h

theorem Realizes.models {X : Syntactic.Theory (nativeER D)} (h : Realizes M a X.sentences) :
    Discrete.mk M ∈ (Pure.room S).modelsOf ((rules D a).obj S) :=
  Proofs.Logic.Isabelle.Logics.Ground.realizes_models h

/-- Decode an arbitrary admitted Pure model by testing validity of each judgment. -/
def reduct (D : DerivationSystem J) (a : J → Pure.Sentence S)
    (N : ((rooms.{u} (rules D a)).obj S).Mod) : Syntactic.Theory (nativeER D) where
  sentences := {j | Pure.Valid N.obj.as (a j)}
  closed _ h := logic_sound.{u} (rules D a) S _ _ (map_derives h) N
    (fun _ ⟨_, hp, eq⟩ => eq ▸ hp)

/-- The judgment translation is a corridor even before proving model expansion. -/
def corridor (D : DerivationSystem J) (a : J → Pure.Sentence S) :
    nativeRoom.{u} D ⟶ (rooms.{u} (rules D a)).obj S where
  sen := a
  mod :=
    { obj N := Discrete.mk (ULift.up (reduct D a N))
      map f := eqToHom (congrArg (fun N => Discrete.mk (ULift.up (reduct D a N)))
        (ObjectProperty.FullSubcategory.ext (congrArg Discrete.mk (Discrete.eq_of_hom f.hom))))
      map_id _ := Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _
      map_comp _ _ := Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _ }
  sat _ _ := Iff.rfl

/-- Select the signature that declares the symbols used by the encoding. -/
def fromRules (D : DerivationSystem J) (a : J → Pure.Sentence S) :
    Inst.CoHom (native.{u} D) (family.{u}.obj (rules D a)) where
  Φ := (Functor.const (Discrete Unit) (C := HolSig)).obj S
  ρ :=
    { app _ := corridor D a
      naturality _ _ _ := by
        change 𝟙 (nativeRoom.{u} D) ≫ corridor D a = corridor D a ≫ (rooms.{u} (rules D a)).map (𝟙 S)
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }

abbrev fromNative (D : DerivationSystem J) (code : J ↪ ℕ) :
    Inst.CoHom (native.{u} D) (family.{u}.obj (axioms D code)) :=
  fromRules D (sentence code)

theorem reduct_model {X : Syntactic.Theory (nativeER D)} (h : Realizes M a X.sentences) :
    reduct D a (AxiomFamily.model Pure.inst.{u} (rules D a) S (Discrete.mk M) h.models) = X :=
  Syntactic.Theory.ext (Set.ext h.valid_iff)

theorem expansive_of_realizes (h : ∀ X : Syntactic.Theory (nativeER D),
    ∃ M : Pure.Model.{u} S, Realizes M a X.sentences) : (fromRules.{u} D a).ModelExpansive :=
  fun _ N => let ⟨M, hm⟩ := h N.as.down
    ⟨AxiomFamily.model Pure.inst.{u} _ S (Discrete.mk M) hm.models,
      congrArg (fun X => Discrete.mk (ULift.up X)) (reduct_model hm)⟩

theorem modelExpansive (D : DerivationSystem J) (code : J ↪ ℕ) :
    (fromNative.{u} D code).ModelExpansive :=
  expansive_of_realizes fun X => ⟨_, realizes code X.sentences⟩

theorem native_entails (D : DerivationSystem J) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ (nativeRoom.{u} D).Entails Γ j :=
  ⟨fun h N hn => N.as.down.closed _ ((nativeER D).mono hn h),
   fun h => h (Discrete.mk (ULift.up (Syntactic.generated (nativeER D) Γ)))
     (Syntactic.subset_generated (nativeER D) Γ)⟩

theorem entails_iff_of_expansive (h : (fromRules.{u} D a).ModelExpansive) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ ((rooms.{u} (rules D a)).obj S).Entails (a '' Γ) (a j) :=
  (native_entails D Γ j).trans ((fromRules D a).entails_iff h (Discrete.mk ()) Γ j)

theorem entails_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔
      ((rooms.{u} (axioms D code)).obj signature).Entails (sentence code '' Γ) (sentence code j) :=
  entails_iff_of_expansive (modelExpansive D code) Γ j

/-- The reverse implication uses soundness in the expanded native theories,
so it covers all rules of the embedded Pure kernel. -/
theorem derives_iff_of_expansive (h : (fromRules.{u} D a).ModelExpansive) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔ (logic.{0} (rules D a)).Derives S (a '' Γ) (a j) :=
  ⟨map_derives, fun d => (entails_iff_of_expansive h Γ j).mpr (logic_sound.{u} _ _ _ _ d)⟩

theorem derives_set_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : Set J) (j : J) :
    (nativeER D).Derives Γ j ↔
      (logic.{0} (axioms D code)).Derives signature (sentence code '' Γ) (sentence code j) :=
  derives_iff_of_expansive (modelExpansive.{0} D code) Γ j

theorem derives_iff (D : DerivationSystem J) (code : J ↪ ℕ) (Γ : List J) (j : J) :
    D.derives Γ j ↔ (logic.{0} (axioms D code)).Derives signature
      (sentence code '' {p | p ∈ Γ}) (sentence code j) :=
  (Structural.onSet_list D.derives_closed.weak Γ j).symm.trans (derives_set_iff D code _ j)

theorem derives_empty_iff (D : DerivationSystem J) (code : J ↪ ℕ) (j : J) :
    D.derives [] j ↔ (logic.{0} (axioms D code)).Derives signature ∅ (sentence code j) := by
  have h := derives_set_iff D code ∅ j
  erw [Set.image_empty] at h
  exact (h.symm.trans (by simpa [nativeER] using Structural.onSet_list D.derives_closed.weak [] j)).symm

/-- Reading the semantic closure on encoded judgments gives exactly the closed
native theorems, even though Pure has many additional sentences. -/
theorem mem_semanticClosure (D : DerivationSystem J) (code : J ↪ ℕ) (j : J) :
    sentence code j ∈ (AxiomFamily.semanticClosure Pure.inst.{u} (axioms D code)).obj signature ↔
      D.derives [] j := by
  have h := (entails_iff.{u} D code ∅ j).symm
  erw [Set.image_empty] at h
  exact (AxiomFamily.entails_empty_iff Pure.inst.{u} _ _ _).symm.trans
    (h.trans (by simpa [nativeER] using Structural.onSet_list D.derives_closed.weak [] j))

/-- A concrete semantics for the native judgments need only validate the
individual rules to produce theories. No completeness is implied. -/
def theoryOf {N : Type*} {sat : N → J → Prop} (h : D.LocallySound sat) (m : N) :
    Syntactic.Theory (nativeER D) where
  sentences := {j | sat m j}
  closed _ d := let ⟨_, hs, hd⟩ := d
    DerivationSystem.derives_soundFor h _ _ hd m hs

/-- The canonical expansion of one native theory. -/
noncomputable def expand (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) : ((rooms.{u} (axioms D code)).obj signature).Mod :=
  AxiomFamily.model Pure.inst.{u} _ _ (Discrete.mk (interpretationOf code X.sentences))
    (realizes code X.sentences).models

@[simp] theorem reduct_expand (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) :
    reduct D (sentence code) (expand.{u} D code X) = X :=
  reduct_model (realizes code X.sentences)

theorem sat_expand_iff (D : DerivationSystem J) (code : J ↪ ℕ)
    (X : Syntactic.Theory (nativeER D)) (j : J) :
    ((rooms.{u} (axioms D code)).obj signature).Sat (expand D code X) (sentence code j) ↔
      j ∈ X.sentences :=
  (realizes code X.sentences).valid_iff j

theorem concrete_iff (code : J ↪ ℕ) {N : Type*} {sat : N → J → Prop}
    (h : D.LocallySound sat) (m : N) (j : J) :
    ((rooms.{u} (axioms D code)).obj signature).Sat
      (expand D code (theoryOf h m)) (sentence code j) ↔ sat m j :=
  sat_expand_iff D code (theoryOf h m) j

/-- The observations of two admitted models agree exactly when their reducts agree. -/
theorem reduct_eq_iff (D : DerivationSystem J) (a : J → Pure.Sentence S)
    (M N : ((rooms.{u} (rules D a)).obj S).Mod) :
    reduct D a M = reduct D a N ↔ ∀ j, Pure.Valid M.obj.as (a j) ↔ Pure.Valid N.obj.as (a j) :=
  ⟨fun h j => Set.ext_iff.mp (congrArg Syntactic.Theory.sentences h) j,
   fun h => Syntactic.Theory.ext (Set.ext h)⟩

variable (D : DerivationSystem J) (code : J ↪ ℕ)

/-- Canonical expansions represent all observational classes of admitted models. -/
theorem representative_unique (M : ((rooms.{u} (axioms D code)).obj signature).Mod) :
    ∃! X : Syntactic.Theory (nativeER D),
      ∀ j, Pure.Valid (expand.{u} D code X).obj.as (sentence code j) ↔
        Pure.Valid M.obj.as (sentence code j) :=
  ⟨reduct D (sentence code) M,
   (reduct_eq_iff D (sentence code) _ M).mp (reduct_expand D code _),
   fun X h => (reduct_expand D code X).symm.trans ((reduct_eq_iff D (sentence code) _ M).mpr h)⟩

noncomputable def modelEmbedding :
    ULift.{u + 1} (Syntactic.Theory (nativeER D)) ↪ ((rooms.{u} (axioms D code)).obj signature).Mod :=
  ⟨fun X => expand D code X.down, fun _ _ e => ULift.ext
    ((reduct_expand D code _).symm.trans ((congrArg (reduct D (sentence code)) e).trans
      (reduct_expand D code _)))⟩

/-- Image judgments and canonical representatives, with ambient Pure satisfaction. -/
noncomputable abbrev fragment : CoIns.{0, 0, 0, u + 1, u + 1} :=
  Syntactic.oneSignature (Image.room ((rooms.{u} (axioms D code)).obj signature)
    (Set.range (sentence code)) (Set.range (modelEmbedding D code)))

/-- A two-sided isomorphism of one-signature institutions. -/
noncomputable def fragmentIso : native.{u} D ≅ fragment.{u} D code :=
  Syntactic.roomsToInstitutions.mapIso
    (Image.iso (R := (rooms.{u} (axioms D code)).obj signature)
      (fun (X : ULift.{u + 1} (Syntactic.Theory (nativeER D))) (j : J) => j ∈ X.down.sentences)
      ⟨sentence code, sentence_injective code⟩
      (modelEmbedding D code) (fun X => sat_expand_iff D code X.down))

/-! ## Concrete models -/

variable {N : Type*} {sat : N → J → Prop}

/-- Truth sets realized by concrete models. This forgets distinctions that
no native judgment can express. It depends on the native satisfaction alone. -/
abbrev Observations (sat : N → J → Prop) :=
  ULift.{u + 1} ↥(Set.range (fun m => {j | sat m j}))

abbrev concrete (sat : N → J → Prop) : CoIns.{0, 0, 0, u + 1, u + 1} :=
  Syntactic.oneSignature (Image.native (fun (X : Observations.{u} sat) j => j ∈ X.down.val))

variable {D} (h : D.LocallySound sat)

/-- Local soundness makes each realized truth set a closed native theory. -/
def observedTheory (X : Observations.{u} sat) : Syntactic.Theory (nativeER D) where
  sentences := X.down.val
  closed j d := by
    obtain ⟨m, e⟩ := X.down.property
    rw [← e] at d ⊢
    exact (theoryOf h m).closed j d

noncomputable def concreteEmbedding :
    Observations.{u} sat ↪ ((rooms.{u} (axioms D code)).obj signature).Mod :=
  Function.Embedding.trans
    ⟨fun X => ULift.up (observedTheory h X),
      fun _ _ e => ULift.ext (Subtype.ext (congrArg (fun x => x.down.sentences) e))⟩
    (modelEmbedding D code)

/-- Only expansions of truth sets realized by the specified concrete semantics. -/
noncomputable abbrev concreteFragment : CoIns.{0, 0, 0, u + 1, u + 1} :=
  Syntactic.oneSignature (Image.room ((rooms.{u} (axioms D code)).obj signature)
    (Set.range (sentence code)) (Set.range (concreteEmbedding code h)))

/-- Comparing observable models on both sides avoids any assumption of
definability of the concrete model class by the rule instances. -/
noncomputable def concreteIso : concrete.{u} sat ≅ concreteFragment.{u} code h :=
  Syntactic.roomsToInstitutions.mapIso
    (Image.iso (R := (rooms.{u} (axioms D code)).obj signature)
      (fun (X : Observations.{u} sat) (j : J) => j ∈ X.down.val)
      ⟨sentence code, sentence_injective code⟩ (concreteEmbedding code h)
      (fun X => sat_expand_iff D code (observedTheory h X)))

end Silmaril.Logic.Isabelle.Logics.Ground
