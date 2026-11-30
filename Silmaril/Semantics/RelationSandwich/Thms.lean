module

public import Silmaril.Semantics.RelationSandwich.Defs
import Silmaril.Proofs.Semantics.RelationSandwich.Basic

public section

namespace Silmaril.Semantics.RelationSandwich

open TranslationCeiling

variable {A B C D : Type*}
variable {S T W : RelationSandwich A B} {P Q R V H : SetRel A B}

@[simp] theorem lower_bounds (L U : SetRel A B) : (bounds L U).lower = L := rfl
@[simp] theorem upper_bounds (L U : SetRel A B) : (bounds L U).upper = U := rfl
@[simp] theorem bounds_lower_upper (S : RelationSandwich A B) : bounds S.lower S.upper = S := rfl

theorem le_iff : S ≤ T ↔ S.lower ≤ T.lower ∧ T.upper ≤ S.upper := Iff.rfl

theorem lower_mono : Monotone (lower : RelationSandwich A B → SetRel A B) :=
  fun _ _ h => h.1

theorem upper_antitone : Antitone (upper : RelationSandwich A B → SetRel A B) :=
  fun _ _ h => h.2

@[simp] theorem exactEmbedding_apply (R : SetRel A B) : exactEmbedding R = exactly R := rfl
@[simp] theorem lower_exactly (R : SetRel A B) : (exactly R).lower = R := rfl
@[simp] theorem upper_exactly (R : SetRel A B) : (exactly R).upper = R := rfl

theorem exact_iff_eq_exactly_lower : S.Exact ↔ S = exactly S.lower :=
  ⟨fun h => Prod.ext rfl h.symm, fun h => (congrArg upper h).symm⟩

/-- The precision order restricted to the diagonal is equality. -/
@[simp] theorem exactly_le_exactly_iff : exactly R ≤ exactly V ↔ R = V :=
  ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ le_rfl⟩

@[simp] theorem lowerEmbedding_lower (R : SetRel A B) : (lowerEmbedding R).lower = R := rfl
@[simp] theorem lowerEmbedding_upper (R : SetRel A B) : (lowerEmbedding R).upper = ⊤ := rfl
@[simp] theorem upperEmbedding_lower (R : (SetRel A B)ᵒᵈ) : (upperEmbedding R).lower = ⊥ := rfl
@[simp] theorem upperEmbedding_upper (R : (SetRel A B)ᵒᵈ) :
    (upperEmbedding R).upper = OrderDual.ofDual R := rfl

theorem lowerOnly_iff_eq_lowerEmbedding : S.LowerOnly ↔ S = lowerEmbedding S.lower :=
  ⟨fun h => Prod.ext rfl h, fun h => congrArg upper h⟩

theorem upperOnly_iff_eq_upperEmbedding :
    S.UpperOnly ↔ S = upperEmbedding (OrderDual.toDual S.upper) :=
  ⟨fun h => Prod.ext h rfl, fun h => congrArg lower h⟩

@[simp] theorem lowerEmbedding_le_iff : lowerEmbedding R ≤ S ↔ R ≤ S.lower :=
  ⟨And.left, fun h => ⟨h, (le_top : S.upper ≤ ⊤)⟩⟩

@[simp] theorem upperEmbedding_le_iff :
    upperEmbedding (OrderDual.toDual R) ≤ S ↔ S.upper ≤ R :=
  ⟨And.right, fun h => ⟨bot_le, h⟩⟩

theorem bot_eq : (⊥ : RelationSandwich A B) = bounds ⊥ ⊤ := rfl
theorem top_eq : (⊤ : RelationSandwich A B) = bounds ⊤ ⊥ := rfl

theorem inf_eq (S T : RelationSandwich A B) :
    S ⊓ T = bounds (S.lower ⊓ T.lower) (S.upper ⊔ T.upper) := rfl

theorem sup_eq (S T : RelationSandwich A B) :
    S ⊔ T = bounds (S.lower ⊔ T.lower) (S.upper ⊓ T.upper) := rfl

theorem sInf_eq (X : Set (RelationSandwich A B)) :
    sInf X = bounds (sInf (lower '' X)) (sSup (upper '' X)) := rfl

theorem sSup_eq (X : Set (RelationSandwich A B)) :
    sSup X = bounds (sSup (lower '' X)) (sInf (upper '' X)) := rfl

theorem iInf_eq {I : Sort*} (S : I → RelationSandwich A B) :
    (⨅ i, S i) = bounds (⨅ i, (S i).lower) (⨆ i, (S i).upper) :=
  Prod.ext (Prod.fst_iInf S) (Prod.snd_iInf S)

theorem iSup_eq {I : Sort*} (S : I → RelationSandwich A B) :
    (⨆ i, S i) = bounds (⨆ i, (S i).lower) (⨅ i, (S i).upper) :=
  Prod.ext (Prod.fst_iSup S) (Prod.snd_iSup S)

theorem compatible_iff_le_exactly : S.Compatible R ↔ S ≤ exactly R := Iff.rfl

theorem Compatible.mem_of_lower {p : A × B} (h : S.Compatible R) (hp : p ∈ S.lower) :
    p ∈ R := h.1 hp

theorem Compatible.mem_upper {p : A × B} (h : S.Compatible R) (hp : p ∈ R) :
    p ∈ S.upper := h.2 hp

theorem Compatible.of_le (h : T.Compatible R) (le : S ≤ T) : S.Compatible R :=
  ⟨le.1.trans h.1, h.2.trans le.2⟩

theorem compatible_sup_iff : (S ⊔ T).Compatible R ↔ S.Compatible R ∧ T.Compatible R := by
  simp only [compatible_iff_le_exactly, sup_le_iff]

theorem compatible_iSup_iff {I : Sort*} (S : I → RelationSandwich A B) :
    (⨆ i, S i).Compatible R ↔ ∀ i, (S i).Compatible R := by
  simp only [compatible_iff_le_exactly, iSup_le_iff]

theorem Consistent.of_le (h : T.Consistent) (le : S ≤ T) : S.Consistent :=
  le.1.trans (h.trans le.2)

theorem consistent_iff_exists : S.Consistent ↔ ∃ R, S.Compatible R :=
  ⟨fun h => ⟨S.lower, le_rfl, h⟩, fun ⟨_, hl, hu⟩ => hl.trans hu⟩

theorem not_consistent_iff : ¬ S.Consistent ↔ ∃ p, S.Conflict p := Set.not_subset

theorem not_consistent_top_iff : ¬ (⊤ : RelationSandwich A B).Consistent ↔ Nonempty (A × B) :=
  not_consistent_iff.trans ⟨fun ⟨p, _⟩ => ⟨p⟩, fun ⟨p⟩ => ⟨p, Set.mem_univ p, Set.notMem_empty p⟩⟩

theorem Conflict.mono {p : A × B} (h : S.Conflict p) (le : S ≤ T) : T.Conflict p :=
  ⟨le.1 h.1, fun hu => h.2 (le.2 hu)⟩

theorem exact_iff_existsUnique : S.Exact ↔ ∃! R, S.Compatible R := by
  constructor
  · exact fun eq => ⟨S.lower, ⟨le_rfl, eq.le⟩, fun _ h => le_antisymm (h.2.trans eq.ge) h.1⟩
  · exact fun ⟨_, ⟨hl, hu⟩, unique⟩ => (unique _ ⟨le_rfl, hl.trans hu⟩).trans
      (unique _ ⟨hl.trans hu, le_rfl⟩).symm

@[simp] theorem compatible_exactly_iff : (exactly V).Compatible R ↔ R = V :=
  ⟨fun h => le_antisymm h.2 h.1, fun eq => ⟨eq.ge, eq.le⟩⟩

@[simp] theorem lower_restrict (S : RelationSandwich A B) (P : SetRel A B) :
    (S.restrict P).lower = P ⊓ S.lower := rfl

@[simp] theorem upper_restrict (S : RelationSandwich A B) (P : SetRel A B) :
    (S.restrict P).upper = P ⊓ S.upper := rfl

@[simp] theorem restrict_exactly (P R : SetRel A B) :
    (exactly R).restrict P = exactly (P ⊓ R) := rfl

theorem restrict_mono (P : SetRel A B) : Monotone (fun S : RelationSandwich A B => S.restrict P) :=
  fun _ _ h => ⟨inf_le_inf_left P h.1, inf_le_inf_left P h.2⟩

theorem compatibleOn_iff : S.CompatibleOn P R ↔ (S.restrict P).Compatible (P ⊓ R) :=
  Proofs.Semantics.RelationSandwich.compatibleOn_iff

@[simp] theorem lowerEmbedding_compatibleOn_iff :
    (lowerEmbedding R).CompatibleOn P V ↔ SoundOn P V R :=
  ⟨And.left, fun h => ⟨h, le_top⟩⟩

@[simp] theorem upperEmbedding_compatibleOn_iff :
    (upperEmbedding (OrderDual.toDual R)).CompatibleOn P V ↔ CompleteOn P V R :=
  ⟨And.right, fun h => ⟨inf_le_right.trans bot_le, h⟩⟩

theorem compatibleOn_inf_iff :
    S.CompatibleOn (P ⊓ H) V ↔
      RelativeSoundOn P V S.lower H ∧ RelativeCompleteOn P V S.upper H := Iff.rfl

/-- Equal endpoints fix the compatible relation within the given profile. -/
theorem ExactOn.compatibleOn_iff (h : S.ExactOn P) :
    S.CompatibleOn P V ↔ P ⊓ V = P ⊓ S.lower := by
  have hs : S.restrict P = exactly (P ⊓ S.lower) := exact_iff_eq_exactly_lower.mp h
  rw [RelationSandwich.compatibleOn_iff, hs, compatible_exactly_iff]
/-- Coexistence with a fixed validity relation is refinement to its exact
bounds on the profile. -/
theorem compatibleOn_iff_le_exactly : S.CompatibleOn P V ↔ S.restrict P ≤ exactly (P ⊓ V) :=
  compatibleOn_iff.trans compatible_iff_le_exactly

theorem CompatibleOn.of_le (h : T.CompatibleOn P R) (le : S ≤ T) : S.CompatibleOn P R :=
  compatibleOn_iff.mpr ((compatibleOn_iff.mp h).of_le (restrict_mono P le))

theorem CompatibleOn.restrict_profile (h : S.CompatibleOn P R) (hp : Q ≤ P) :
    S.CompatibleOn Q R :=
  ⟨(inf_le_inf_right _ hp).trans h.1, (inf_le_inf_right _ hp).trans h.2⟩

theorem consistentOn_iff_exists : S.ConsistentOn P ↔ ∃ R, S.CompatibleOn P R :=
  ⟨fun h => ⟨S.lower, inf_le_right, h.trans inf_le_right⟩,
    fun ⟨_, h⟩ =>
      let h' := compatibleOn_iff.mp h
      h'.1.trans h'.2⟩

theorem not_consistentOn_iff : ¬ S.ConsistentOn P ↔ ∃ p ∈ P, S.Conflict p := by
  rw [ConsistentOn, not_consistent_iff]
  exact ⟨fun ⟨p, h, hu⟩ => ⟨p, h.1, h.2, fun u => hu ⟨h.1, u⟩⟩,
    fun ⟨p, hp, hl, hu⟩ => ⟨p, ⟨hp, hl⟩, fun u => hu u.2⟩⟩

/-- The exact bounds fix the candidate relation on the profile. -/
theorem compatibleOn_exactly_iff :
    (exactly V).CompatibleOn P R ↔ P ⊓ R = P ⊓ V := by
  rw [compatibleOn_iff]
  exact compatible_exactly_iff

/-- Existence of a sound compatible relation only requires soundness of the
lower bound, in addition to consistency on the profile. -/
theorem compatibleOn_sound_exists :
    (∃ R, S.CompatibleOn P R ∧ SoundOn P V R) ↔
      S.ConsistentOn P ∧ SoundOn P V S.lower :=
  Proofs.Semantics.RelationSandwich.compatibleOn_sound_exists

/-- On a consistent profile, the upper endpoint tests soundness of all
compatible relations under the additional premise H. -/
theorem relativeSoundOn_upper_iff (h : S.ConsistentOn P) :
    (∀ R, S.CompatibleOn P R → RelativeSoundOn P V R H) ↔
      RelativeSoundOn P V S.upper H :=
  Proofs.Semantics.RelationSandwich.relativeSoundOn_upper_iff h

@[simp] theorem lower_comp (S : RelationSandwich A B) (T : RelationSandwich B C) :
    (S.comp T).lower = S.lower.comp T.lower := rfl

@[simp] theorem upper_comp (S : RelationSandwich A B) (T : RelationSandwich B C) :
    (S.comp T).upper = S.upper.comp T.upper := rfl

theorem mem_lower_comp {T : RelationSandwich B C} {a : A} {c : C} :
    (a, c) ∈ (S.comp T).lower ↔ ∃ b, (a, b) ∈ S.lower ∧ (b, c) ∈ T.lower := Iff.rfl

theorem mem_upper_comp {T : RelationSandwich B C} {a : A} {c : C} :
    (a, c) ∈ (S.comp T).upper ↔ ∃ b, (a, b) ∈ S.upper ∧ (b, c) ∈ T.upper := Iff.rfl

theorem comp_assoc (S : RelationSandwich A B) (T : RelationSandwich B C)
    (W : RelationSandwich C D) : (S.comp T).comp W = S.comp (T.comp W) :=
  Prod.ext (SetRel.comp_assoc _ _ _) (SetRel.comp_assoc _ _ _)

@[simp] theorem identity_comp (S : RelationSandwich A B) : (identity A).comp S = S :=
  Prod.ext (SetRel.id_comp _) (SetRel.id_comp _)

@[simp] theorem comp_identity (S : RelationSandwich A B) : S.comp (identity B) = S :=
  Prod.ext (SetRel.comp_id _) (SetRel.comp_id _)

@[simp] theorem exactly_comp (R : SetRel A B) (Q : SetRel B C) :
    (exactly R).comp (exactly Q) = exactly (R.comp Q) := rfl

theorem lowerEmbedding_comp_le (R : SetRel A B) (Q : SetRel B C) :
    lowerEmbedding (R.comp Q) ≤ (lowerEmbedding R).comp (lowerEmbedding Q) :=
  lowerEmbedding_le_iff.mpr le_rfl

theorem lowerEmbedding_comp [Nonempty B] (R : SetRel A B) (Q : SetRel B C) :
    (lowerEmbedding R).comp (lowerEmbedding Q) = lowerEmbedding (R.comp Q) :=
  Proofs.Semantics.RelationSandwich.lowerEmbedding_comp R Q

theorem upperEmbedding_comp (R : SetRel A B) (Q : SetRel B C) :
    (upperEmbedding (OrderDual.toDual R)).comp (upperEmbedding (OrderDual.toDual Q)) =
      upperEmbedding (OrderDual.toDual (R.comp Q)) :=
  Prod.ext (SetRel.empty_comp _) rfl

theorem comp_mono {S' : RelationSandwich A B} {T T' : RelationSandwich B C}
    (hS : S ≤ S') (hT : T ≤ T') : S.comp T ≤ S'.comp T' :=
  ⟨SetRel.comp_subset_comp hS.1 hT.1, SetRel.comp_subset_comp hS.2 hT.2⟩

theorem Compatible.comp {T : RelationSandwich B C} {Q : SetRel B C}
    (hS : S.Compatible R) (hT : T.Compatible Q) : (S.comp T).Compatible (R.comp Q) :=
  ⟨SetRel.comp_subset_comp hS.1 hT.1, SetRel.comp_subset_comp hS.2 hT.2⟩

/-- Restrict each leg before composing so that the witness respects both profiles. -/
theorem CompatibleOn.comp_restrict {T : RelationSandwich B C} {Q W : SetRel B C}
    (hS : S.CompatibleOn P R) (hT : T.CompatibleOn Q W) :
    ((S.restrict P).comp (T.restrict Q)).Compatible ((P ⊓ R).comp (Q ⊓ W)) :=
  (compatibleOn_iff.mp hS).comp (compatibleOn_iff.mp hT)

theorem Consistent.comp {T : RelationSandwich B C}
    (hS : S.Consistent) (hT : T.Consistent) : (S.comp T).Consistent :=
  SetRel.comp_subset_comp hS hT

/-- The precision meet with a consistent left member is consistent. -/
theorem Consistent.inf (h : S.Consistent) : (S ⊓ T).Consistent :=
  h.of_le inf_le_left

/-- A nonempty family of consistent bounds has a consistent precision meet. -/
theorem consistent_sInf {X : Set (RelationSandwich A B)} (hne : X.Nonempty)
    (h : ∀ S ∈ X, S.Consistent) : (sInf X).Consistent :=
  let ⟨S, hs⟩ := hne; (h S hs).of_le (sInf_le hs)

/-- The precision meet in the consistent subtype. -/
def meet (S T : ConsistentBounds A B) : ConsistentBounds A B :=
  ⟨S.val ⊓ T.val, S.property.inf⟩

theorem le_meet_iff (S T W : ConsistentBounds A B) :
    W ≤ meet S T ↔ W ≤ S ∧ W ≤ T :=
  show W.val ≤ S.val ⊓ T.val ↔ W.val ≤ S.val ∧ W.val ≤ T.val from le_inf_iff

/-- The consistent subtype has meets of nonempty sets. -/
def nonemptyMeet (X : Set (ConsistentBounds A B)) (hne : X.Nonempty) : ConsistentBounds A B :=
  ⟨sInf (Subtype.val '' X), consistent_sInf (hne.image Subtype.val)
    (Set.forall_mem_image.mpr fun S _ => S.property)⟩

theorem le_nonemptyMeet_iff {X : Set (ConsistentBounds A B)} (hne : X.Nonempty)
    (W : ConsistentBounds A B) : W ≤ nonemptyMeet X hne ↔ ∀ S ∈ X, W ≤ S := by
  change W.val ≤ sInf (Subtype.val '' X) ↔ _
  rw [le_sInf_iff, Set.forall_mem_image]
  exact ⟨fun h _ hs => h hs, fun h _ hs => h _ hs⟩

theorem consistent_sSup_iff (X : Set (RelationSandwich A B)) :
    (sSup X).Consistent ↔ ∀ S ∈ X, ∀ T ∈ X, S.lower ≤ T.upper := by
  simp only [Consistent, sSup_eq, lower_bounds, upper_bounds, sSup_le_iff,
    le_sInf_iff, Set.forall_mem_image]
  exact ⟨fun h _ hs _ ht => h ht hs, fun h _ ht _ hs => h _ hs _ ht⟩

theorem consistent_sup_iff (hS : S.Consistent) (hT : T.Consistent) :
    (S ⊔ T).Consistent ↔ S.lower ≤ T.upper ∧ T.lower ≤ S.upper := by
  simp only [sup_eq, Consistent, lower_bounds, upper_bounds, sup_le_iff, le_inf_iff]
  exact ⟨fun ⟨a, b⟩ => ⟨b.1, a.2⟩, fun ⟨a, b⟩ => ⟨⟨hS, b⟩, a, hT⟩⟩

/-- The precision join is available when both cross inclusions hold. -/
def join (S T : ConsistentBounds A B)
    (h : S.val.lower ≤ T.val.upper ∧ T.val.lower ≤ S.val.upper) : ConsistentBounds A B :=
  ⟨S.val ⊔ T.val, (consistent_sup_iff S.property T.property).mpr h⟩

theorem join_le_iff (S T W : ConsistentBounds A B)
    (h : S.val.lower ≤ T.val.upper ∧ T.val.lower ≤ S.val.upper) :
    join S T h ≤ W ↔ S ≤ W ∧ T ≤ W := sup_le_iff (a := S.val) (b := T.val) (c := W.val)

/-- A consistent common refinement exists exactly when the cross inclusions hold. -/
theorem exists_consistent_upper_iff (S T : ConsistentBounds A B) :
    (∃ W : ConsistentBounds A B, S ≤ W ∧ T ≤ W) ↔
      S.val.lower ≤ T.val.upper ∧ T.val.lower ≤ S.val.upper :=
  ⟨fun ⟨W, a, b⟩ => (consistent_sup_iff S.property T.property).mp (W.property.of_le (sup_le a b)),
    fun h => ⟨join S T h, @le_sup_left _ _ S.val T.val, @le_sup_right _ _ S.val T.val⟩⟩

theorem collapseConflict_mono : Monotone (collapseConflict : RelationSandwich A B → _) :=
  Proofs.Semantics.RelationSandwich.collapseConflict_mono

@[simp] theorem collapseConflict_eq_top_iff : collapseConflict S = ⊤ ↔ ¬ S.Consistent :=
  Proofs.Semantics.RelationSandwich.collapseConflict_eq_top_iff

theorem collapseConflict_le_coe_iff (S : RelationSandwich A B) (W : ConsistentBounds A B) :
    collapseConflict S ≤ (W : WithTop (ConsistentBounds A B)) ↔ S ≤ W.val :=
  Proofs.Semantics.RelationSandwich.collapseConflict_le_coe_iff S W

/-- The image of the ambient join is the least upper bound after collapsing conflicts. -/
theorem collapseConflict_sup_le_iff (W : WithTop (ConsistentBounds A B)) :
    collapseConflict (S ⊔ T) ≤ W ↔ collapseConflict S ≤ W ∧ collapseConflict T ≤ W := by
  cases W with
  | top => exact iff_of_true le_top ⟨le_top, le_top⟩
  | coe W => simp only [collapseConflict_le_coe_iff, sup_le_iff]

end Silmaril.Semantics.RelationSandwich
