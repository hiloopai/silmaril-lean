module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Defs
public import Silmaril.Semantics.Brookes.Defs
public import Mathlib.Order.Hom.Basic
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Basic
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Sets
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Transport
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Shuffle

/-! # Per-name projections and interleavings: theorems

The statements are grouped as in `Defs`. Proofs are in
`Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving`. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs.Interleaving

variable {N N' N'' : Type}

/-! ## Renaming events -/

/-- Renaming an event depends only on where its own name goes. -/
theorem mapName_congr {f g : N → N'} (e : Event N) (h : f e.vfsName = g e.vfsName) :
    Event.mapName f e = Event.mapName g e :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.mapName_congr e h

theorem strip_mapName (f : N → N') (e : Event N) : strip (Event.mapName f e) = strip e :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.strip_mapName f e

theorem strip_tag (n : N) (e : Event Unit) : strip (tag n e) = e :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.strip_tag n e

/-- `strip` loses nothing but the name. -/
theorem tag_strip {n : N} {e : Event N} (h : e.vfsName = n) : tag n (strip e) = e :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.tag_strip h

section Decidable

variable [DecidableEq N]

/-! ## Projections and bundles -/

theorem project_cons (n : N) (e : Event N) (t : Trace N) :
    project n (e :: t) = if e.vfsName = n then strip e :: project n t else project n t :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_cons n e t

theorem project_append (n : N) (t u : Trace N) :
    project n (t ++ u) = project n t ++ project n u :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_append n t u

theorem project_eq_nil_iff (n : N) (t : Trace N) :
    project n t = [] ↔ ∀ e ∈ t, e.vfsName ≠ n :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_eq_nil_iff n t

theorem bundle_nil : bundle ([] : Trace N) = Bundle.empty := rfl

/-- `bundle` is a monoid map from traces under `++` to bundles under namewise `++`. -/
theorem bundle_append (t u : Trace N) :
    bundle (t ++ u) = Bundle.append (bundle t) (bundle u) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_append t u

theorem bundle_cons (e : Event N) (t : Trace N) :
    bundle (e :: t) = Bundle.cons e (bundle t) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_cons e t

/-- `bundle` forgets only interleaving: equal bundles mean the traces are permutations
of each other with the same order on every name. -/
theorem bundle_eq_bundle_iff (t u : Trace N) :
    bundle t = bundle u ↔ t.Perm u ∧ ∀ n, project n t = project n u :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_eq_bundle_iff t u

/-! ## Support and realizability -/

/-- A finite trace has finitely many nonempty projections. -/
theorem support_bundle_finite (t : Trace N) : (Bundle.support (bundle t)).Finite :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.support_bundle_finite t

theorem support_bundle_subset (t : Trace N) :
    Bundle.support (bundle t) ⊆ {n | n ∈ t.map Event.vfsName} :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.support_bundle_subset t

/-- The sequential interleaving realizes every bundle whose support it covers. -/
theorem bundle_sequential (names : List N) (hn : names.Nodup) (b : Bundle N)
    (hcover : ∀ n, b n ≠ [] → n ∈ names) : bundle (sequential names b) = b :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_sequential names hn b hcover

/-- The realizable bundles are exactly the finitely supported ones. -/
theorem realizable_iff_support_finite (b : Bundle N) :
    Realizable b ↔ (Bundle.support b).Finite :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.realizable_iff_support_finite b

/-- Over infinitely many names, not every dependent function is a bundle. -/
theorem bundle_not_surjective [Infinite N] : ¬ Function.Surjective (bundle (N := N)) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_not_surjective

/-! ## The fiber: all interleavings -/

theorem nil_mem_interleavings_iff (b : Bundle N) :
    ([] : Trace N) ∈ interleavings b ↔ b = Bundle.empty :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.nil_mem_interleavings_iff b

/-- Exact recursive characterization of the fiber: an interleaving of `b` starts with
the head of some nonempty local trace, put back on its name, and continues with an
interleaving of what remains. -/
theorem cons_mem_interleavings_iff (e : Event N) (t : Trace N) (b : Bundle N) :
    e :: t ∈ interleavings b ↔
      (b e.vfsName).head? = some (strip e) ∧ t ∈ interleavings (Bundle.pop e.vfsName b) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.cons_mem_interleavings_iff e t b

theorem interleavings_nonempty_iff (b : Bundle N) :
    (interleavings b).Nonempty ↔ Realizable b := Iff.rfl

theorem interleavings_disjoint {b c : Bundle N} (h : b ≠ c) :
    Disjoint (interleavings b) (interleavings c) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.interleavings_disjoint h

/-! ## Galois connection between trace sets and bundle sets -/

/-- Direct image is left adjoint to inverse image. -/
theorem gc : GaloisConnection (bundles (N := N)) traces :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.gc

theorem interleavings_eq_traces (b : Bundle N) : interleavings b = traces {b} := rfl

/-- Counit: image after preimage keeps exactly the realizable bundles. -/
theorem bundles_traces (B : Set (Bundle N)) :
    bundles (traces B) = B ∩ {b | Realizable b} :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_traces B

theorem bundles_traces_of_subset {B : Set (Bundle N)} (h : B ⊆ {b | Realizable b}) :
    bundles (traces B) = B :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_traces_of_subset h

/-- Unit: saturation is extensive. -/
theorem subset_saturate (S : TraceSet N) : S ⊆ saturate S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.subset_saturate S

theorem saturate_mono {S T : TraceSet N} (h : S ⊆ T) : saturate S ⊆ saturate T :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturate_mono h

theorem saturate_saturate (S : TraceSet N) : saturate (saturate S) = saturate S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturate_saturate S

/-- Saturation adds every interleaving of every bundle present. -/
theorem saturate_eq_iUnion (S : TraceSet N) :
    saturate S = ⋃ t ∈ S, interleavings (bundle t) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturate_eq_iUnion S

theorem saturated_iff_saturate_eq (S : TraceSet N) : Saturated S ↔ saturate S = S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_iff_saturate_eq S

theorem saturated_traces (B : Set (Bundle N)) : Saturated (traces B) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_traces B

/-- Into a saturated set, the image order reflects the trace-set order. -/
theorem bundles_subset_bundles_iff {S T : TraceSet N} (hT : Saturated T) :
    bundles S ⊆ bundles T ↔ S ⊆ T :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_subset_bundles_iff hT

theorem saturated_iff_exists_traces (S : TraceSet N) :
    Saturated S ↔ ∃ B, S = traces B :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_iff_exists_traces S

/-- Saturated trace sets are equivalent, as a lattice, to sets of realizable bundles. -/
def saturatedEquiv :
    {S : TraceSet N // Saturated S} ≃o {B : Set (Bundle N) // B ⊆ {b | Realizable b}} where
  toFun S := ⟨bundles S.1, fun _ ⟨t, _, h⟩ => ⟨t, h⟩⟩
  invFun B := ⟨traces B.1, saturated_traces B.1⟩
  left_inv S := Subtype.ext ((saturated_iff_saturate_eq S.1).1 S.2)
  right_inv B := Subtype.ext (bundles_traces_of_subset B.2)
  map_rel_iff' {_ T} := bundles_subset_bundles_iff T.2

theorem saturated_iUnion {ι : Sort*} (S : ι → TraceSet N) (h : ∀ i, Saturated (S i)) :
    Saturated (⋃ i, S i) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_iUnion S h

theorem saturated_iInter {ι : Sort*} (S : ι → TraceSet N) (h : ∀ i, Saturated (S i)) :
    Saturated (⋂ i, S i) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_iInter S h

theorem saturated_compl {S : TraceSet N} (h : Saturated S) : Saturated Sᶜ :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.saturated_compl h

/-- The image keeps cross-name correlation; the marginals may add bundles. -/
theorem bundles_subset_marginals (S : TraceSet N) : bundles S ⊆ marginals S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_subset_marginals S

/-! ## Append -/

theorem bundles_concat (S T : TraceSet N) :
    bundles (TraceSet.concat S T) = Bundle.concat (bundles S) (bundles T) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_concat S T

/-- Only an inclusion: interleavings of `b ++ c` may move events of `c` before events
of `b` on other names (see `Examples`). -/
theorem concat_traces_subset (B C : Set (Bundle N)) :
    TraceSet.concat (traces B) (traces C) ⊆ traces (Bundle.concat B C) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.concat_traces_subset B C

theorem realizable_append {b c : Bundle N} (hb : Realizable b) (hc : Realizable c) :
    Realizable (Bundle.append b c) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.realizable_append hb hc

/-! ## Filtering to a subset of names -/

theorem project_restrict (P : N → Prop) [DecidablePred P] (n : N) (t : Trace N) :
    project n (Trace.restrict P t) = if P n then project n t else [] :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_restrict P n t

/-- Filtering commutes with bundling, name by name. -/
theorem bundle_restrict (P : N → Prop) [DecidablePred P] (t : Trace N) :
    bundle (Trace.restrict P t) = Bundle.restrict P (bundle t) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_restrict P t

theorem bundles_image_restrict (P : N → Prop) [DecidablePred P] (S : TraceSet N) :
    bundles (TraceSet.restrict P S) = Bundle.restrict P '' bundles S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_image_restrict P S

/-- Filtering the interleavings of a realizable bundle gives exactly the interleavings
of the filtered bundle. -/
theorem image_restrict_interleavings (P : N → Prop) [DecidablePred P] {b : Bundle N}
    (hb : Realizable b) :
    TraceSet.restrict P (interleavings b) = interleavings (Bundle.restrict P b) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.image_restrict_interleavings P hb

end Decidable

/-! ## Transport along name maps -/

/-- The local trace of a target merges, in global order, every source name that
maps to it. -/
theorem project_mapName [DecidableEq N'] (f : N → N') (n' : N') (t : Trace N) :
    project n' (Trace.mapName f t) = (t.filter fun e => decide (f e.vfsName = n')).map strip :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_mapName f n' t

theorem project_mapName_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (n : N) (t : Trace N) :
    project (f n) (Trace.mapName f t) = project n t :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_mapName_of_injective hf n t

/-- Names outside the range of the renaming are empty. -/
theorem project_mapName_of_not_mem_range [DecidableEq N'] (f : N → N') {n' : N'}
    (h : ∀ n, f n ≠ n') (t : Trace N) : project n' (Trace.mapName f t) = [] :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.project_mapName_of_not_mem_range
    f h t

theorem bundle_mapName_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (t : Trace N) :
    bundle (Trace.mapName f t) = Bundle.extend f (bundle t) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_mapName_of_injective hf t

/-- Injective renaming of trace sets is bundle renaming of their images. -/
theorem bundles_image_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (S : TraceSet N) :
    bundles (TraceSet.image f S) = Bundle.extend f '' bundles S :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundles_image_of_injective hf S

theorem image_mapName_interleavings_of_injective [DecidableEq N] [DecidableEq N']
    {f : N → N'} (hf : Function.Injective f) (b : Bundle N) :
    Trace.mapName f '' interleavings b = interleavings (Bundle.extend f b) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.image_mapName_interleavings_of_injective
    hf b

theorem bundle_mapName_equiv [DecidableEq N] [DecidableEq N'] (σ : N ≃ N')
    (t : Trace N) : bundle (Trace.mapName σ t) = bundle t ∘ σ.symm :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.bundle_mapName_equiv σ t

theorem image_mapName_interleavings_equiv [DecidableEq N] [DecidableEq N'] (σ : N ≃ N')
    (b : Bundle N) : Trace.mapName σ '' interleavings b = interleavings (b ∘ σ.symm) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.image_mapName_interleavings_equiv
    σ b

/-- Bundle naturality holds exactly for injective renamings. For a noninjective
renaming, the merged local trace depends on the source interleaving, which the
source bundle no longer records. -/
theorem exists_bundle_naturality_iff [DecidableEq N] [DecidableEq N'] (f : N → N') :
    (∃ g : Bundle N → Bundle N', ∀ t, bundle (Trace.mapName f t) = g (bundle t)) ↔
      Function.Injective f :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.exists_bundle_naturality_iff f

/-! ## Two names: Brookes shuffles -/

/-- Over `Bool`, the interleavings of a bundle are the Brookes shuffles of its two
tagged local traces. -/
theorem mem_interleavings_bool_iff_shuffle (t : Trace Bool) (b : Bundle Bool) :
    t ∈ interleavings b ↔
      Silmaril.Semantics.Brookes.Shuffle ((b true).map (tag true))
        ((b false).map (tag false)) t :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving.mem_interleavings_bool_iff_shuffle t b

end Silmaril.Machine.SQLite.Spec.Vfs.Interleaving
