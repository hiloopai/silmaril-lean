module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Event
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Trace
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.TraceSet

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

/-! # Laws of VFS traces and trace sets

No law below assumes a closure property of a trace set. Name maps are arbitrary
functions unless a statement says `Function.Injective`.

Relation to existing work:
* `TraceSet.toLanguage` is the identity onto Mathlib's `Language (Event N)`:
  `concat`/`unit` are its multiplication and one, and `image` is `Language.map`
  of `Event.mapName`, so the monoid laws below are Mathlib's semiring laws, and
  Kleene star is available through `Language`'s `KleeneAlgebra` instance.
* `Trace.mapNameHom` is `FreeMonoid.map Event.mapName`.
* Event renaming is the trace-level counterpart of `Op.mapName`/`Free.mapName`
  in `Spec/Vfs/Thms.lean`; `fold_simulation` there relates programs, while this
  file relates observations. -/

variable {N N' N'' : Type}

/-! ## Events: transport keeps the exact reply -/

/-- Renaming never changes a reply's type. -/
theorem Op.resp_mapName (f : N → N') (o : Op N) : (o.mapName f).Resp = o.Resp :=
  Proofs.Machine.SQLite.Spec.Vfs.Op.resp_mapName f o

/-- The operation of a renamed event is the renamed operation. -/
@[simp] theorem Event.op_mapName (f : N → N') (e : Event N) :
    (e.mapName f).op = e.op.mapName f := rfl

/-- The reply of a renamed event is the original reply, as a heterogeneous equality. -/
theorem Event.response_mapName_heq (f : N → N') (e : Event N) :
    HEq (e.mapName f).response e.response :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.response_mapName_heq f e

/-- The reply of a renamed event, carried back, is exactly the original reply. -/
@[simp] theorem Event.respUnmapName_response_mapName (f : N → N') (e : Event N) :
    e.op.respUnmapName f (e.mapName f).response = e.response :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.respUnmapName_response_mapName f e

@[simp] theorem Event.mapName_id (e : Event N) : e.mapName id = e :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.mapName_id e

theorem Event.mapName_comp (g : N' → N'') (f : N → N') (e : Event N) :
    e.mapName (g ∘ f) = (e.mapName f).mapName g :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.mapName_comp g f e

@[simp] theorem Event.vfsName_mapName (f : N → N') (e : Event N) :
    (e.mapName f).vfsName = f e.vfsName :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.vfsName_mapName f e

@[simp] theorem Event.path_mapName (f : N → N') (e : Event N) :
    (e.mapName f).path = e.path :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.path_mapName f e

/-- Event renaming is faithful exactly when the name map is injective. -/
theorem Event.mapName_injective_iff {f : N → N'} :
    Function.Injective (Event.mapName f) ↔ Function.Injective f :=
  ⟨Proofs.Machine.SQLite.Spec.Vfs.injective_of_event_mapName_injective,
   Proofs.Machine.SQLite.Spec.Vfs.Event.mapName_injective⟩

/-- Moving an event into a subtype and back is the identity. -/
@[simp] theorem Event.toSubtype_mapName_val (p : N → Prop) (e : Event N) (h : p e.vfsName) :
    (e.toSubtype p h).mapName Subtype.val = e :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.toSubtype_mapName_val p e h

/-- Re-embedding an event of the subtype and restricting again recovers it. -/
@[simp] theorem Event.toSubtype?_mapName_val (p : N → Prop) [DecidablePred p]
    (x : Event (Subtype p)) : (x.mapName Subtype.val).toSubtype? p = some x :=
  Proofs.Machine.SQLite.Spec.Vfs.Event.toSubtype?_mapName_val p x

/-! ## Traces: transport is a monoid homomorphism and a functor -/

@[simp] theorem Trace.mapName_nil (f : N → N') : Trace.mapName f [] = [] := rfl

@[simp] theorem Trace.mapName_cons (f : N → N') (e : Event N) (t : Trace N) :
    Trace.mapName f (e :: t) = e.mapName f :: t.mapName f := rfl

@[simp] theorem Trace.mapName_append (f : N → N') (s t : Trace N) :
    (s ++ t).mapName f = s.mapName f ++ t.mapName f := List.map_append

@[simp] theorem Trace.length_mapName (f : N → N') (t : Trace N) :
    (t.mapName f).length = t.length := List.length_map _

/-- `mapNameHom` is `mapName` on underlying lists. -/
theorem Trace.mapNameHom_apply (f : N → N') (t : FreeMonoid (Event N)) :
    FreeMonoid.toList (Trace.mapNameHom f t) = Trace.mapName f (FreeMonoid.toList t) := rfl

@[simp] theorem Trace.mapName_id (t : Trace N) : t.mapName id = t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_id t

theorem Trace.mapName_comp (g : N' → N'') (f : N → N') (t : Trace N) :
    t.mapName (g ∘ f) = (t.mapName f).mapName g :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_comp g f t

/-- Renaming a trace renames its sequence of VFS names. -/
theorem Trace.vfsNames_mapName (f : N → N') (t : Trace N) :
    (t.mapName f).map Event.vfsName = (t.map Event.vfsName).map f :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.vfsNames_mapName f t

/-- Trace renaming is faithful exactly when the name map is injective. -/
theorem Trace.mapName_injective_iff {f : N → N'} :
    Function.Injective (Trace.mapName f) ↔ Function.Injective f :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_injective_iff

/-! ## Traces: subset filters -/

@[simp] theorem Trace.filterBy_nil (b : N → Bool) : Trace.filterBy b [] = [] := rfl

@[simp] theorem Trace.filterBy_append (b : N → Bool) (s t : Trace N) :
    (s ++ t).filterBy b = s.filterBy b ++ t.filterBy b := List.filter_append ..

@[simp] theorem Trace.restrict_nil (p : N → Prop) [DecidablePred p] :
    Trace.restrict p ([] : Trace N) = [] := rfl

@[simp] theorem Trace.restrict_append (p : N → Prop) [DecidablePred p] (s t : Trace N) :
    (s ++ t).restrict p = s.restrict p ++ t.restrict p := List.filter_append ..

/-- Bridge from the predicate filter to the Boolean filter. -/
theorem Trace.restrict_eq_filterBy_decide (p : N → Prop) [DecidablePred p] (t : Trace N) :
    t.restrict p = t.filterBy (fun n => decide (p n)) := rfl

/-- Bridge from the Boolean filter to the predicate filter. -/
theorem Trace.filterBy_eq_restrict (b : N → Bool) (t : Trace N) :
    t.filterBy b = t.restrict (fun n => b n = true) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.filterBy_eq_restrict b t

@[simp] theorem Trace.mem_restrict (p : N → Prop) [DecidablePred p] (t : Trace N)
    (e : Event N) : e ∈ t.restrict p ↔ e ∈ t ∧ p e.vfsName :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mem_restrict p t e

theorem Trace.restrict_restrict (p q : N → Prop) [DecidablePred p] [DecidablePred q]
    (t : Trace N) : (t.restrict p).restrict q = t.restrict (fun n => p n ∧ q n) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.restrict_restrict p q t

theorem Trace.restrict_of_forall (p : N → Prop) [DecidablePred p] (t : Trace N)
    (h : ∀ e ∈ t, p e.vfsName) : t.restrict p = t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.restrict_of_forall p t h

/-- Filtering naturality: filtering a renamed trace by `b` is renaming the trace
    filtered by the pulled-back test `b ∘ f`. -/
theorem Trace.mapName_filterBy (f : N → N') (b : N' → Bool) (t : Trace N) :
    (t.mapName f).filterBy b = (t.filterBy (b ∘ f)).mapName f :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_filterBy f b t

/-- Filtering naturality with the inverse image of the chosen names:
    `fun n => f n ∈ S` is membership in `f ⁻¹' S`. -/
theorem Trace.mapName_restrict_mem (f : N → N') (S : Set N') [DecidablePred (· ∈ S)]
    (t : Trace N) :
    (t.mapName f).restrict (· ∈ S) = (t.restrict (fun n => f n ∈ S)).mapName f :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_restrict f _ t

/-- Re-embedding the subtype restriction is the filter. -/
@[simp] theorem Trace.toSubtype_mapName_val (p : N → Prop) [DecidablePred p] (t : Trace N) :
    (t.toSubtype p).mapName Subtype.val = t.restrict p :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.toSubtype_mapName_val p t

/-- Restricting a re-embedded subtype trace recovers it. -/
@[simp] theorem Trace.mapName_val_toSubtype (p : N → Prop) [DecidablePred p]
    (t : Trace (Subtype p)) : (t.mapName Subtype.val).toSubtype p = t :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.mapName_val_toSubtype p t

@[simp] theorem Trace.toSubtype_append (p : N → Prop) [DecidablePred p] (s t : Trace N) :
    (s ++ t).toSubtype p = s.toSubtype p ++ t.toSubtype p := List.filterMap_append

/-! ## Trace sets: the power-set lattice and transport

`TraceSet N` is `Set (Trace N)`, so it carries Mathlib's complete Boolean
algebra: `≤` is `⊆`, joins are unions and meets are intersections. -/

theorem TraceSet.le_iff_subset (L M : TraceSet N) : L ≤ M ↔ L ⊆ M := Iff.rfl

theorem TraceSet.mem_image (f : N → N') (L : TraceSet N) (t : Trace N') :
    t ∈ L.image f ↔ ∃ s ∈ L, s.mapName f = t := Iff.rfl

theorem TraceSet.mem_preimage (f : N → N') (M : TraceSet N') (t : Trace N) :
    t ∈ M.preimage f ↔ t.mapName f ∈ M := Iff.rfl

/-- Image is left adjoint to preimage. -/
theorem TraceSet.gc_image_preimage (f : N → N') :
    GaloisConnection (TraceSet.image f) (TraceSet.preimage f) :=
  fun _ _ => Set.image_subset_iff

theorem TraceSet.image_mono (f : N → N') : Monotone (TraceSet.image f) :=
  (TraceSet.gc_image_preimage f).monotone_l

theorem TraceSet.preimage_mono (f : N → N') : Monotone (TraceSet.preimage f) :=
  (TraceSet.gc_image_preimage f).monotone_u

theorem TraceSet.image_id (L : TraceSet N) : L.image id = L :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.image_id L

theorem TraceSet.image_comp (g : N' → N'') (f : N → N') (L : TraceSet N) :
    L.image (g ∘ f) = (L.image f).image g :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.image_comp g f L

theorem TraceSet.preimage_id (M : TraceSet N) : M.preimage id = M :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.preimage_id M

theorem TraceSet.preimage_comp (g : N' → N'') (f : N → N') (M : TraceSet N'') :
    M.preimage (g ∘ f) = (M.preimage g).preimage f :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.preimage_comp g f M

/-- Image preserves all joins (it is a left adjoint). -/
theorem TraceSet.image_iUnion {ι : Sort _} (f : N → N') (L : ι → TraceSet N) :
    TraceSet.image f (⋃ i, L i) = ⋃ i, TraceSet.image f (L i) := Set.image_iUnion

theorem TraceSet.image_empty (f : N → N') : TraceSet.image f (∅ : TraceSet N) = ∅ := Set.image_empty _

/-- Preimage preserves all meets (it is a right adjoint). -/
theorem TraceSet.preimage_iInter {ι : Sort _} (f : N → N') (M : ι → TraceSet N') :
    TraceSet.preimage f (⋂ i, M i) = ⋂ i, TraceSet.preimage f (M i) := Set.preimage_iInter

/-- Preimage also preserves all joins and complements. -/
theorem TraceSet.preimage_iUnion {ι : Sort _} (f : N → N') (M : ι → TraceSet N') :
    TraceSet.preimage f (⋃ i, M i) = ⋃ i, TraceSet.preimage f (M i) := Set.preimage_iUnion

theorem TraceSet.preimage_compl (f : N → N') (M : TraceSet N') :
    TraceSet.preimage f Mᶜ = (M.preimage f)ᶜ := Set.preimage_compl

/-- Image of a meet lies below the meet of the images. -/
theorem TraceSet.image_inter_subset (f : N → N') (L M : TraceSet N) :
    TraceSet.image f (L ∩ M) ⊆ L.image f ∩ M.image f := Set.image_inter_subset _ _ _

/-- Image does not preserve meets in general: renaming two names to one. -/
theorem TraceSet.image_inter_ne :
    ∃ L M : TraceSet Bool,
      TraceSet.image (fun _ => ()) (L ∩ M) ≠ L.image (fun _ => ()) ∩ M.image (fun _ => ()) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.image_inter_ne

/-- Under an injective name map, image preserves binary meets. -/
theorem TraceSet.image_inter {f : N → N'} (hf : Function.Injective f) (L M : TraceSet N) :
    TraceSet.image f (L ∩ M) = L.image f ∩ M.image f :=
  Set.image_inter (Trace.mapName_injective_iff.mpr hf)

/-- Under an injective name map, preimage after image is the identity. -/
theorem TraceSet.preimage_image {f : N → N'} (hf : Function.Injective f) (L : TraceSet N) :
    (L.image f).preimage f = L :=
  Set.preimage_image_eq _ (Trace.mapName_injective_iff.mpr hf)

theorem TraceSet.image_preimage_subset (f : N → N') (M : TraceSet N') :
    (M.preimage f).image f ⊆ M := Set.image_preimage_subset _ _

/-! ## Trace sets: concatenation -/

theorem TraceSet.mem_concat (L M : TraceSet N) (t : Trace N) :
    t ∈ L.concat M ↔ ∃ a ∈ L, ∃ b ∈ M, a ++ b = t := Iff.rfl

@[simp] theorem TraceSet.mem_unit (t : Trace N) : t ∈ (TraceSet.unit : TraceSet N) ↔ t = [] :=
  Iff.rfl

/-- Concatenation is the multiplication of Mathlib's `Language`. -/
theorem TraceSet.toLanguage_concat (L M : TraceSet N) :
    TraceSet.toLanguage (L.concat M) = TraceSet.toLanguage L * TraceSet.toLanguage M := rfl

theorem TraceSet.toLanguage_unit : TraceSet.toLanguage (TraceSet.unit : TraceSet N) = 1 := rfl

/-- Image is `Language.map` of event renaming. -/
theorem TraceSet.toLanguage_image (f : N → N') (L : TraceSet N) :
    TraceSet.toLanguage (L.image f) = Language.map (Event.mapName f) (TraceSet.toLanguage L) :=
  rfl

theorem TraceSet.concat_assoc (L M K : TraceSet N) :
    (L.concat M).concat K = L.concat (M.concat K) :=
  mul_assoc (TraceSet.toLanguage L) (TraceSet.toLanguage M) (TraceSet.toLanguage K)

@[simp] theorem TraceSet.unit_concat (L : TraceSet N) : TraceSet.unit.concat L = L :=
  one_mul (TraceSet.toLanguage L)

@[simp] theorem TraceSet.concat_unit (L : TraceSet N) : L.concat TraceSet.unit = L :=
  mul_one (TraceSet.toLanguage L)

@[simp] theorem TraceSet.empty_concat (L : TraceSet N) : TraceSet.concat (∅ : TraceSet N) L = ∅ :=
  Set.image2_empty_left

@[simp] theorem TraceSet.concat_empty (L : TraceSet N) : TraceSet.concat L (∅ : TraceSet N) = ∅ :=
  Set.image2_empty_right

theorem TraceSet.concat_mono {L L' M M' : TraceSet N} (hL : L ⊆ L') (hM : M ⊆ M') :
    L.concat M ⊆ L'.concat M' := Set.image2_subset hL hM

/-- Join-continuity on the left: concatenation preserves all unions. -/
theorem TraceSet.iUnion_concat {ι : Sort _} (L : ι → TraceSet N) (M : TraceSet N) :
    TraceSet.concat (⋃ i, L i) M = ⋃ i, TraceSet.concat (L i) M := Set.image2_iUnion_left _ _ _

/-- Join-continuity on the right: concatenation preserves all unions. -/
theorem TraceSet.concat_iUnion {ι : Sort _} (L : TraceSet N) (M : ι → TraceSet N) :
    TraceSet.concat L (⋃ i, M i) = ⋃ i, TraceSet.concat L (M i) := Set.image2_iUnion_right _ _ _

/-! ## Trace sets: naturality of concatenation and filters -/

theorem TraceSet.image_concat (f : N → N') (L M : TraceSet N) :
    (L.concat M).image f = (L.image f).concat (M.image f) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.image_concat f L M

theorem TraceSet.image_unit (f : N → N') :
    (TraceSet.unit : TraceSet N).image f = TraceSet.unit := Set.image_singleton

/-- Renaming is letter-to-letter, so preimage also commutes with concatenation. -/
theorem TraceSet.preimage_concat (f : N → N') (L M : TraceSet N') :
    (L.concat M).preimage f = (L.preimage f).concat (M.preimage f) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.preimage_concat f L M

theorem TraceSet.preimage_unit (f : N → N') :
    (TraceSet.unit : TraceSet N').preimage f = TraceSet.unit :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.preimage_unit f

theorem TraceSet.filterBy_concat (b : N → Bool) (L M : TraceSet N) :
    (L.concat M).filterBy b = (L.filterBy b).concat (M.filterBy b) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.filterBy_concat b L M

theorem TraceSet.restrict_concat (p : N → Prop) [DecidablePred p] (L M : TraceSet N) :
    (L.concat M).restrict p = (L.restrict p).concat (M.restrict p) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.restrict_concat p L M

theorem TraceSet.toSubtype_concat (p : N → Prop) [DecidablePred p] (L M : TraceSet N) :
    (L.concat M).toSubtype p = (L.toSubtype p).concat (M.toSubtype p) :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.toSubtype_concat p L M

/-- Filtering naturality on trace sets. -/
theorem TraceSet.image_filterBy (f : N → N') (b : N' → Bool) (L : TraceSet N) :
    (L.image f).filterBy b = (L.filterBy (b ∘ f)).image f :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.image_filterBy f b L

/-- Re-embedding the subtype restriction of a trace set is its filter. -/
theorem TraceSet.toSubtype_image_val (p : N → Prop) [DecidablePred p] (L : TraceSet N) :
    (L.toSubtype p).image Subtype.val = L.restrict p :=
  Proofs.Machine.SQLite.Spec.Vfs.TraceSet.toSubtype_image_val p L

theorem TraceSet.restrict_iUnion {ι : Sort _} (p : N → Prop) [DecidablePred p]
    (L : ι → TraceSet N) : TraceSet.restrict p (⋃ i, L i) = ⋃ i, TraceSet.restrict p (L i) := Set.image_iUnion

end Silmaril.Machine.SQLite.Spec.Vfs
