module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Reading
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Reading

/-! # Exact operands determine the simultaneous target equations -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core
open Numeric.Source.Meaning.Varying (Incoming atModel data payloads)
variable {k : Nat} {h : Header k} {w notes s} (o : Origin h w notes s)
    {T : TypeModel} (hd : w.types = Numeric.Vector.types T)

theorem Row.specifies {i src} (a : Row h w notes s i src) :
    ∃ ns ty site, s.familySpecs.lookup (h.name i) = some (ns, ty) ∧
      (h.spec i).Specifies ns (Numeric.Class.Qualified.lookup (w := w) ns notes site) ty ∧
      s.pendingFamilies.lookup (h.name i) = some (h.spec i).lower ∧
      (Numeric.Class.specifications notes).lookup (s.key (h.name i)) = some (h.spec i) := by
  rw [← a.named]; cases a.frozen with
  | signed hs hq hp he => exact ⟨_, _, _, hs, hq, hp, he⟩
  | forward _ no => have h := a.signed; rw [no] at h; contradiction

include o in
theorem Origin.key_injective (i) : Function.Injective (fun d => (h.need i d).key) := by
  obtain ⟨_, _, _, _, sig, _⟩ := (o.row i).specifies
  apply List.nodup_ofFn.mp
  change (List.ofFn (Numeric.Class.Need.key ∘ (h.spec i).needs.get)).Nodup
  rw [← List.map_ofFn, List.ofFn_get]; exact sig.2.2.2

theorem Origin.pick_self (i) (d) : (o.route i i).pick d = d :=
  o.key_injective i ((o.route i i).nominal d)

/-- A chain of calls forwards the same dictionary as a direct call. -/
theorem Origin.pick_comp (i j l) (d) : (o.route i j).pick ((o.route j l).pick d) = (o.route i l).pick d :=
  o.key_injective i (((o.route i j).nominal _).trans (((o.route j l).nominal d).trans ((o.route i l).nominal d).symm))

/-- The same tree works for every compatible incoming interpretation. -/
theorem Origin.reading : Nonempty (Forest o hd) :=
  ⟨fun i => Classical.choice (Proofs.reading o hd i)⟩

variable (ys : Forest o hd) (M : Incoming w.frame) (base : data w.frame M)
    (V : @Pattern.Includes (Numeric.Vector.types T) _ _ (atModel (w := w.frame) hd M) (Numeric.Vector.model T))

include base in
theorem equations_iff (v : h.Index) (inputs : ∀ i, payloads w.frame M v.val v.property (ys i).term)
    (δ : TyEnv h.params.types.length) (f : @Table (Numeric.Vector.types T) _ _ (h.sig v) δ Id) :
    letI := Numeric.Vector.types T
    Equations o hd ys M v δ f ↔ step (o.bodies V.hom v) (atModel (w := w.frame) hd M) δ f = f :=
  Proofs.equations o hd ys M v base V inputs δ f

include base in
theorem targets_source_iff (inputs : ∀ (v : h.Index) i, payloads w.frame M v.val v.property (ys i).term)
    (Y : @Model (Numeric.Vector.types T) h.fragment) :
    letI := Numeric.Vector.types T
    ClosedTargets (o.sides V.hom) ((atModel (w := w.frame) hd M).sum Y) ↔
      ∀ v δ, Equations o hd ys M v δ (h.tables Y v δ) := by
  let _ := Numeric.Vector.types T
  erw [o.targets_iff]; unfold Origin.solutions Family.solutions
  simp only [h.table_eq]; exact forall_congr' fun v => forall_congr' fun δ =>
    (equations_iff o hd ys M base V v (inputs v) δ _).symm

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
