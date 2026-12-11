module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Defs
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Indexed.Elimination

/-! # Elimination at every indexed assignment -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination

open Lem Lem.Datatype
open Lem.Datatype (Header Group)
open Lem.Datatype.Indexed (Carrier Labels Results)
open Lem.Datatype.Indexed.Coordinates

variable {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  {F : Core.Fragment} {f : Core.Hom L.fragment F} {M : Core.Interpretation F}
  {h : L.Realizes M.types} (V : Family.Supply)

/-- The open equations on constructed values are necessary and sufficient
for correct guarded observation on the entire indexed carrier. -/
theorem laws_iff (build : Builds f M h) : Laws f V M ↔ Matches f M h :=
  Proofs.laws_iff V build

/-- The full datatype interpretation suffices. It also fixes off-tag
defaults and updates, which the match law does not require. -/
theorem of_reduct (eq : (M.reduct f).terms = h.model) : Builds f M h ∧ Laws f V M :=
  Proofs.of_reduct V eq

variable {R : Results heads} {b : L.Branches M.types R} (v : Decoder b)
  (i : H.Index) (q : Lem.Datatype.Indexed.Instance (heads i)) (c : G.Tag i)

/-- Each recursive field is folded at the assignment computed by its edge.
The decoder need only work on constructed nodes. -/
theorem probe (build : Builds f M h) (ok : Laws f V M) (x : Carrier M.types (heads i) q) :
    v.probe i q c (h.fold b i q x) =
      (observe f M i q c x).map (foldArgs h b i q c) := by
  rw [probe_fold, (laws_iff V build).mp ok]; split <;> rfl

/-- Successful observation identifies exactly the input node. -/
theorem observe_iff (build : Builds f M h) (ok : Laws f V M)
    (x : Carrier M.types (heads i) q) (xs : @Core.Curried.Args _ M.types _ q.2 (L.args i q.1 c)) :
    observe f M i q c x = some xs ↔ x = h.make i q c xs := by
  rw [(laws_iff V build).mp ok, h.match_iff]; split <;> simp_all

/-- Check a separately resolved curried constructor by observing its result.
The criterion works even for nullary constructors. -/
theorem constructor_iff (build : Builds f M h) (ok : Laws f V M)
    (z : F.Const ⟨_, L.ctorTy i c q.1⟩) :
    letI := M.types
    (∀ xs, observe f M i q c (Core.Curried.uncurry q.2 _ _ (M.terms _ z q.2) xs) = some xs) ↔
      M.terms _ z q.2 = h.model _ (.ctor i c q.1) q.2 := by
  let _ := M.types
  simp only [observe_iff V i q c build ok, ← h.ctor_eq]
  exact funext_iff.symm.trans (uncurried q.2 (L.args i q.1 c) _).injective.eq_iff

/-- Every recursive position actually recovered by this match is smaller. -/
theorem child_lt (build : Builds f M h) (ok : Laws f V M)
    {x : Carrier M.types (heads i) q} {xs : @Core.Curried.Args _ M.types _ q.2 (L.args i q.1 c)}
    (hit : observe f M i q c x = some xs) (j : G.Slot i c) :
    Lem.Datatype.Indexed.Label.All q (fun k r y => h.nodeCount k r y < h.nodeCount i q x)
      (L.slot i c j) (h.ready i c j) (xs j) := by
  rw [(observe_iff V i q c build ok x xs).mp hit]
  exact h.child_lt i q c xs j

/-- No failures or payload changes can be hidden by this fold. -/
theorem probe_iff (build : Builds f M h) : Laws f V M ↔
    ∀ i q c x, v.probe i q c (h.fold b i q x) =
      (observe f M i q c x).map (foldArgs h b i q c) :=
  ⟨fun ok i q c => probe V v i q c build ok,
    fun commutes => (laws_iff V build).mpr (Proofs.reflect_probe v commutes)⟩

/-- For *unrestricted* HOL4 sentences fix all the method meanings.
The target view ranges over the image, even if its algebra has extra values. -/
theorem image_iff (eq : (M.reduct f).terms = h.model) (t : Family.family.Assertion L.fragment) :
    Family.family.holds M (Family.family.map f t) ↔
      Family.family.holds ⟨_, model (imageView h v) (imageMaps h v)⟩ t := by
  rw [model_eq (image_preserves h v), ← eq]
  exact Family.family.plain.sat_map _ _ _

/-- The checked HOL link supplies the constructor interpretation and
both sets of equations for its anonymous pattern slots. -/
theorem linked {ss} (d : Lem.Standard.Linked .hol ss) (layout : L.Realizes d.development.world.types) :
    Builds (link d layout) (Development.runtime d.development.world) layout ∧
    Laws (link d layout) V (Development.runtime d.development.world) := by
  let _ := d.development.world.types
  exact of_reduct V (imports d layout).agrees

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination
