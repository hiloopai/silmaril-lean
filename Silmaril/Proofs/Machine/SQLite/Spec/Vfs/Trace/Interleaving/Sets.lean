module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Defs
public import Mathlib.Data.Set.NAry
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Basic

/-! # Proofs: the image/preimage Galois connection, saturation, append and filters -/

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving

variable {N : Type} [DecidableEq N]

/-! ## Galois connection and saturation -/

theorem gc : GaloisConnection (bundles (N := N)) traces := Set.image_preimage

theorem range_bundle : Set.range (bundle (N := N)) = {b | Realizable b} := rfl

theorem interleavings_eq_traces (b : Bundle N) : interleavings b = traces {b} := rfl

theorem interleavings_nonempty_iff (b : Bundle N) :
    (interleavings b).Nonempty ↔ Realizable b := Iff.rfl

theorem interleavings_disjoint {b c : Bundle N} (h : b ≠ c) :
    Disjoint (interleavings b) (interleavings c) := by
  rw [Set.disjoint_left]
  intro t hb hc
  exact h (hb.symm.trans hc)

theorem saturate_eq_iUnion (S : TraceSet N) :
    saturate S = ⋃ t ∈ S, interleavings (bundle t) := by
  ext u
  simp only [saturate, traces, bundles, interleavings, Set.mem_preimage, Set.mem_image,
    Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, h.symm⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, h.symm⟩

theorem saturated_iff_saturate_eq (S : TraceSet N) : Saturated S ↔ saturate S = S := by
  constructor
  · intro h
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro u ⟨t, ht, htu⟩
    exact h htu ht
  · intro h t u htu ht
    rw [← h]
    exact ⟨t, ht, htu⟩

theorem saturated_traces (B : Set (Bundle N)) : Saturated (traces B) := by
  intro t u htu ht
  change bundle u ∈ B
  rw [← htu]
  exact ht

theorem subset_saturate (S : TraceSet N) : S ⊆ saturate S :=
  Set.subset_preimage_image _ _

theorem saturate_mono {S T : TraceSet N} (h : S ⊆ T) : saturate S ⊆ saturate T :=
  Set.preimage_mono (Set.image_mono h)

theorem saturate_saturate (S : TraceSet N) : saturate (saturate S) = saturate S :=
  (saturated_iff_saturate_eq _).1 (saturated_traces _)

theorem saturated_iff_exists_traces (S : TraceSet N) :
    Saturated S ↔ ∃ B, S = traces B := by
  constructor
  · intro h
    exact ⟨bundles S, ((saturated_iff_saturate_eq S).1 h).symm⟩
  · rintro ⟨B, rfl⟩
    exact saturated_traces B

theorem bundles_traces (B : Set (Bundle N)) :
    bundles (traces B) = B ∩ {b | Realizable b} :=
  Set.image_preimage_eq_inter_range

theorem bundles_traces_of_subset {B : Set (Bundle N)} (h : B ⊆ {b | Realizable b}) :
    bundles (traces B) = B := by
  rw [bundles_traces, Set.inter_eq_left.2 h]

/-- Into a saturated set, the image order reflects the trace-set order. -/
theorem bundles_subset_bundles_iff {S T : TraceSet N} (hT : Saturated T) :
    bundles S ⊆ bundles T ↔ S ⊆ T := by
  constructor
  · intro h
    calc S ⊆ saturate S := Set.subset_preimage_image _ _
      _ ⊆ saturate T := Set.preimage_mono h
      _ = T := (saturated_iff_saturate_eq T).1 hT
  · exact Set.image_mono

theorem saturated_iUnion {ι : Sort*} (S : ι → TraceSet N) (h : ∀ i, Saturated (S i)) :
    Saturated (⋃ i, S i) := by
  intro t u htu ht
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
  exact Set.mem_iUnion.2 ⟨i, h i htu hi⟩

theorem saturated_iInter {ι : Sort*} (S : ι → TraceSet N) (h : ∀ i, Saturated (S i)) :
    Saturated (⋂ i, S i) := by
  intro t u htu ht
  exact Set.mem_iInter.2 fun i => h i htu (Set.mem_iInter.1 ht i)

theorem saturated_compl {S : TraceSet N} (h : Saturated S) : Saturated Sᶜ := by
  intro t u htu ht hu
  exact ht (h htu.symm hu)

theorem bundles_subset_marginals (S : TraceSet N) : bundles S ⊆ marginals S := by
  rintro _ ⟨t, ht, rfl⟩ n
  exact ⟨t, ht, rfl⟩

/-! ## Append -/

theorem bundles_concat (S T : TraceSet N) :
    bundles (TraceSet.concat S T) = Bundle.concat (bundles S) (bundles T) :=
  Set.image_image2_distrib bundle_append

theorem concat_traces_subset (B C : Set (Bundle N)) :
    TraceSet.concat (traces B) (traces C) ⊆ traces (Bundle.concat B C) := by
  rintro _ ⟨t, ht, u, hu, rfl⟩
  exact ⟨bundle t, ht, bundle u, hu, (bundle_append t u).symm⟩

theorem realizable_append {b c : Bundle N} (hb : Realizable b) (hc : Realizable c) :
    Realizable (Bundle.append b c) := by
  obtain ⟨t, rfl⟩ := hb
  obtain ⟨u, rfl⟩ := hc
  exact ⟨t ++ u, bundle_append t u⟩

/-! ## Filtering to a subset of names -/

section Restrict

variable (P : N → Prop) [DecidablePred P]

omit [DecidableEq N] in
theorem restrict_cons (e : Event N) (t : Trace N) :
    Trace.restrict P (e :: t) =
      if P e.vfsName then e :: Trace.restrict P t else Trace.restrict P t := by
  by_cases h : P e.vfsName <;>
    simp [Trace.restrict, Trace.filterBy, h]

theorem project_restrict (n : N) (t : Trace N) :
    project n (Trace.restrict P t) = if P n then project n t else [] := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [restrict_cons, project_cons]
    by_cases hpe : P e.vfsName
    · simp only [hpe, ite_true, project_cons, ih]
      by_cases hn : e.vfsName = n
      · subst hn; simp [hpe]
      · simp [hn]
    · simp only [hpe, ite_false, ih]
      by_cases hn : e.vfsName = n
      · subst hn; simp [hpe]
      · simp [hn]

theorem bundle_restrict (t : Trace N) :
    bundle (Trace.restrict P t) = Bundle.restrict P (bundle t) := by
  funext n
  exact project_restrict P n t

theorem bundles_image_restrict (S : TraceSet N) :
    bundles (TraceSet.restrict P S) = Bundle.restrict P '' bundles S := by
  simp only [bundles, TraceSet.restrict, Set.image_image, bundle_restrict]

theorem image_restrict_interleavings {b : Bundle N} (hb : Realizable b) :
    TraceSet.restrict P (interleavings b) = interleavings (Bundle.restrict P b) := by
  ext t'
  constructor
  · rintro ⟨t, ht, rfl⟩
    change bundle (Trace.restrict P t) = _
    rw [bundle_restrict, ht]
  · intro ht'
    change bundle t' = _ at ht'
    obtain ⟨w, hw⟩ := hb
    refine ⟨t' ++ Trace.restrict (fun n => ¬ P n) w, ?_, ?_⟩
    · change bundle _ = b
      rw [bundle_append, ht', bundle_restrict, hw]
      funext n
      by_cases h : P n <;> simp [Bundle.append, Bundle.restrict, h]
    · have h₁ : Trace.restrict P t' = t' := by
        apply Trace.restrict_of_forall
        intro e he
        have hne := project_vfsName_ne_nil he
        rw [← bundle, ht'] at hne
        by_contra hp
        exact hne (by simp [Bundle.restrict, hp])
      have h₂ : Trace.restrict P (Trace.restrict (fun n => ¬ P n) w) = [] := by
        rw [Trace.restrict_restrict]
        apply List.filter_eq_nil_iff.2
        intro e _
        simp
      rw [Trace.restrict_append, h₁, h₂, List.append_nil]

end Restrict

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving
