module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Back

/-! Project paths of feedback and renaming into the original program. Any
contact detected on the saved program witnesses an erased original name. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open Pool.UniformSwap.Contact.Descendants
open scoped Pointwise ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {s D : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}

namespace LocalMap

open Pool.UniformSwap.Contact
variable (a : LocalMap s P Q) (perm : Respects s P)
  (c : Arrow s (known P) (branch Z (known P))) (d : Arrow s (known Q) (branch Z (known Q)))

theorem runSquare
    (sq : Designated.Ref.RunLimit.Square (poolEqRuns A) Set.univ a.saved Q s
      (a.instrument perm c).run d.run Prod.fst) :
    RunSquare (model A).Mt (thr A).sem a.saved (known Q) s (a.instrument perm c).run d.run Prod.fst := by
  let b := a.instrument perm c
  have H : UnifHypRev (model A).Mt (thr A).sem (known a.saved) (known Q) s b.run d.run Prod.fst :=
    ⟨Heap.w1, Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1, mt_equivariant, mt_noInvent,
      (thr A).sem_smul, fun _ _ u => (known a.saved).monotone u, fun _ _ u => (known Q).monotone u,
      b.sup, d.sup, sq.map, b.safe, d.safe, a.mem_proj⟩
  exact ⟨H.runs, a.saved_perm perm, fun D x p sub hx m => (sq.commutes D x p sub hx m).2.2.1⟩

variable (x₀ : X) {z w : Snapshot A X Y}

theorem after_origin (hz : z ∈ a.saved)
    (path : After (model A).Mt (thr A).sem s (a.instrument perm c).run z w) :
    w ∈ a.saved ∧ After (model A).Mt (thr A).sem s c.run (a.origin x₀ z) (a.origin x₀ w) := by
  induction path with
  | refl => exact ⟨hz, .refl⟩
  | tail _ e ih =>
    rcases e with e | ⟨π, fix, rfl⟩
    · obtain ⟨m, b⟩ := a.back_origin perm c x₀ ih.1 e
      exact ⟨m, ih.2.tail (.inl b)⟩
    have e := a.from_smul perm (a.recorded_origin x₀ ih.1) π fix
    exact ⟨a.mem_saved e, ih.2.tail (.inr ⟨π, fix, a.origin_eq x₀ e⟩)⟩

theorem path_origin (hz : z ∈ a.saved)
    (path : Relation.ReflTransGen (a.instrument perm c).BackOne z w) :
    w ∈ a.saved ∧ Relation.ReflTransGen c.BackOne (a.origin x₀ z) (a.origin x₀ w) := by
  induction path with
  | refl => exact ⟨hz, .refl⟩
  | tail _ e ih =>
    obtain ⟨m, b⟩ := a.back_origin perm c x₀ ih.1 e
    exact ⟨m, ih.2.tail b⟩

/-- The incident in the projected loop involves an actual conversion
loss outside the support of the original entry to this batch. -/
theorem loss_origin (hz : z ∈ a.saved) (hw : w ∈ a.saved)
    {ctx : Trial (model A).Mt (thr A).sem s (a.instrument perm c).run z} {n : ℕ}
    (hit : ctx.hit Prod.fst n w) :
    let v := a.origin x₀ w
    ∃ i, i ∉ supp (a.origin x₀ z) ∧ ∃ y u, Ex (a.run v.1) v.2.1 y u ∧
      i ∈ (supp v.1 ∪ supp v.2.1) \ (s ∪ supp y ∪ supp (u, v.2.2)) := by
  dsimp only
  obtain ⟨i, hi⟩ := Trial.hit_private hit
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hi
  have nd : i ∉ ctx.names := fun e => hn (Finset.mem_union_left _ (Finset.mem_union_left _ e))
  have small := a.from_bound perm (a.recorded_origin x₀ hz)
  let _ := ctx.action
  have within := small.trans (Finset.union_subset ctx.bound ctx.start.part)
  have sub := Finset.subset_union_left.trans ctx.bound
  have missed : i ∈ privateNames s Prod.fst w.1 w.2 := Finset.mem_sdiff.mpr
    ⟨hm, fun e => hn (Finset.union_subset_union (Finset.union_subset_union sub subset_rfl) subset_rfl e)⟩
  have orig := a.recorded_origin x₀ hw
  have ex := ((a.track_result orig.1).lower orig.2.1).1
  refine ⟨i, fun m => nd (within m), w.1.1, w.2.1, ex, ?_⟩
  rw [← orig.2.2]
  exact a.forgotten orig missed

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
