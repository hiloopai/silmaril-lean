module

public import Silmaril.Proofs.SSA.ResumptionModel.Choices

/-! Cantor's argument on fixed points. A fresh root is a new state, not a fresh name. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L Fml X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

omit [Infinite 𝔸] in
private theorem fork_embedding (v : Static 𝔸 Fml) :
    Nonempty (Static 𝔸 Y ↪ Static 𝔸 (Head 𝔸 Fml X Y)) := by
  let e (y : Static 𝔸 Y) : RawHead 𝔸 Fml X Y := .op .fork (v.1, v.1) (fun _ => y.1)
  have h (y : Static 𝔸 Y) (π : FinPerm 𝔸) : π • e y = e y := by
    change RawHead.op .fork (π • v.1, π • v.1) (fun _ => π • y.1) = _
    rw [v.2, y.2]
  refine ⟨⟨fun y => ⟨⟨e y, ∅, fun π _ => h y π⟩, fun π => Subtype.ext (h y π)⟩, ?_⟩⟩
  intro a b he
  have eq : e a = e b := congrArg (fun z => z.1.1) he
  exact Subtype.ext (congrFun (eq_of_heq (RawHead.op.inj eq).2.2) (.inr .unit))

variable (E : Seg.NEnv 𝔸 P L)

/-- No transition can cover the invariant layer with name-free states. -/
theorem misses_invariant (p : P) (v : Static 𝔸 Fml) (b : Transition Fml X Y E) :
    ∃ s : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y), Invariant E s ∧ ∀ y : Static 𝔸 Y, b y.1 ≠ s := by
  classical
  obtain ⟨f⟩ := fork_embedding (Y := Y) (X := X) v
  obtain ⟨g⟩ := powerset_segments (Y := Head 𝔸 Fml X Y) E p
  by_contra! h
  choose y hy using fun A : Set (Static 𝔸 Y) => h _ (g (f '' A)).2
  refine Function.cantor_injective y (fun A B eq => f.injective.image_injective ?_)
  apply g.injective
  exact Subtype.ext ((hy A).symm.trans (eq ▸ hy B))

private def add : Arrow 𝔸 Y (Y ⊕ Seg.Pt.{u}) := ⟨.inl, fun _ _ => rfl⟩

private noncomputable def root (b : Transition Fml X Y E)
    (s : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y)) : Transition Fml X (Y ⊕ Seg.Pt.{u}) E :=
  fun x => (Seg.segN 𝔸 E).bind (Sum.elim b (fun _ => s) x)
    fun h => (Seg.segN 𝔸 E).ret (Head.map add h)

private theorem root_covariant (b : Transition Fml X Y E) (hb : Covariant E b)
    (s : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y)) (hs : Invariant E s) : Covariant E (root E b s) := by
  intro π h y p
  unfold root
  rw [segment_map, segment_map]
  cases y with
  | inl y => exact renames_map _ (hb π h y p)
  | inr _ => exact renames_map _ (hs π h p)

private theorem map_back (f : Arrow 𝔸 (Y ⊕ Seg.Pt.{u}) Y)
    (h : f.comp add = MulActionHom.id (FinPerm 𝔸)) (a : Seg.NObs 𝔸 P L (Head 𝔸 Fml X Y)) :
    mapObs (Head.map f) (mapObs (Head.map add) a) = a := by
  rw [← mapObs_comp, ← show Head.map (f.comp add) = (Head.map f).comp (Head.map add)
    from MulActionHom.ext (Head.map_comp _ _), h]
  rw [show Head.map (MulActionHom.id _) = MulActionHom.id _ from MulActionHom.ext Head.map_id,
    mapObs_id]

/-- No final coalgebra for unrestricted wait-fixed segments, already with
one position and a name-free fork annotation. No bound on response types is needed. -/
theorem no_unbounded_final (p : P) (v : Static 𝔸 Fml) (b : Transition Fml X Y E)
    (hb : Covariant E b) :
    ¬ (∀ (Z : Type u) [Nominal 𝔸 Z] (a : Transition Fml X Z E),
      Covariant E a → ∃! f : Arrow 𝔸 Z Y, SegmentHom E a b f) := by
  intro H
  obtain ⟨s, hs, hn⟩ := misses_invariant E p v b
  obtain ⟨f, hf, _⟩ := H _ (root E b s) (root_covariant E b hb s hs)
  have he (x : Y ⊕ Seg.Pt.{u}) (z : P) :
      (b (f x)).1.1 z = mapObs (Head.map f)
        (mapObs (Head.map add) ((Sum.elim b (fun _ => s) x).1.1 z)) := by
    rw [(segmentHom_iff _ _ _ _).mp hf, root, segment_map]
  have hc : SegmentHom E b b (f.comp add) := by
    apply (segmentHom_iff _ _ _ _).mpr
    intro y z
    rw [show Head.map (f.comp add) = (Head.map f).comp (Head.map add)
      from MulActionHom.ext (Head.map_comp _ _), mapObs_comp]
    exact he (.inl y) z
  have hid : SegmentHom E b b (MulActionHom.id (FinPerm 𝔸)) := by
    apply (segmentHom_iff _ _ _ _).mpr
    intro y z
    rw [show Head.map (MulActionHom.id _) = MulActionHom.id _ from MulActionHom.ext Head.map_id,
      mapObs_id]
    rfl
  have hi := (H Y b hb).unique hc hid
  let y : Static 𝔸 Y := ⟨f (.inr .pt), fun π => (f.map_smul π (.inr .pt)).symm⟩
  exact hn y (Subtype.ext (Subtype.ext (funext fun z => (he (.inr .pt) z).trans (map_back f hi _))))

end Silmaril.SSA.ResumptionModel.Proofs
