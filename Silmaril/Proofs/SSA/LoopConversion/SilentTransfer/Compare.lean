module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Save

/-! The save and restore laws in Neel Krishnaswami's switched order.
Only the upper bound on reexecution requires uniqueness. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.LocalMap

open Nom SepAlg Machine Pool Designated.SC.Std
open scoped ProdAlg
noncomputable section

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {s : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}
  (h : LocalMap s P Q) (perm : Respects s P)

def same (s : Finset A) (P : Set (X × State A)) : LocalMap s P P :=
  pure id (fun _ _ _ => rfl) (fun _ _ m => m)

theorem lift_same : (same s P).lift = Arrow.ident s (known P) :=
  Arrow.ext (funext fun _ => Tree.thrF_ret _)

theorem mem_proj (D : Finset A) (z : Y × Undo A X) (p : State A) (m : (z, p) ∈ known h.saved D) :
    (z.1, p) ∈ known Q D := ⟨h.saved_mem z p m.1, m.2⟩

theorem lift_proj : h.proj.lift = Arrow.projection Prod.fst (fun _ _ _ => rfl) h.mem_proj :=
  Arrow.ext (funext fun _ => Tree.thrF_ret _)

theorem project : Arrow.Below h.lift (h.save.lift.seq h.proj.lift) ∧
    Arrow.Below (h.save.lift.seq h.proj.lift) h.lift := by
  rw [← lift_seq]
  constructor
  · apply below
    intro x p y v hx ex
    obtain ⟨r, e⟩ := (h.track_result hx).lift ex
    exact (h.save.compose_exit h.proj).mpr ⟨(y, r), v, e, (exits_ret_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
  apply below
  intro x p y v hx ex
  obtain ⟨⟨z, r⟩, u, e, ret⟩ := (h.save.compose_exit h.proj).mp ex
  obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp ret
  exact ((h.track_result hx).lower e).1

theorem undo : Arrow.Below (h.save.lift.seq (h.restore perm).lift) (Arrow.ident s (known P)) ∧
    Arrow.Below (Arrow.ident s (known P)) (h.save.lift.seq (h.restore perm).lift) := by
  rw [← lift_seq, ← lift_same]
  constructor
  · apply below
    intro x p y v hx ex
    obtain ⟨⟨z, r⟩, u, e, ret⟩ := (h.save.compose_exit (h.restore perm)).mp ex
    change Ex (h.resume (z, r)) _ _ _ at ret
    rw [h.resume_eq (h.save.post hx e)] at ret
    exact (exits_ret_iff _).mpr ⟨rfl, (((h.track_result hx).lower e).2.2 _ _).mp ret⟩
  apply below
  intro x p y v hx ret
  obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp ret
  obtain ⟨⟨z, r⟩, u, e⟩ := h.save.hasExit hx
  apply (h.save.compose_exit (h.restore perm)).mpr
  refine ⟨(z, r), u, e, ?_⟩
  change Ex (h.resume (z, r)) _ _ _
  rw [h.resume_eq (h.save.post hx e)]
  exact (((h.track_result hx).lower e).2.2 _ _).mpr ⟨rfl, rfl⟩

theorem possible : Arrow.Below h.proj.lift ((h.restore perm).lift.seq h.lift) := by
  rw [← lift_seq]
  apply below
  intro z p y v hz ret
  obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp ret
  obtain ⟨x, w, _, ex, done⟩ := h.saved_result hz
  apply ((h.restore perm).compose_exit h).mpr
  refine ⟨x, w, ?_, ex⟩
  change Ex (h.resume z) _ _ _
  rw [h.resume_eq hz]
  exact (done.2 _ _).mpr ⟨rfl, rfl⟩

theorem certain (one : ∀ x p, (x, p) ∈ P → (model A).Mt.OneOut (h.run x) p.1) :
    Arrow.Below ((h.restore perm).lift.seq h.lift) h.proj.lift := by
  rw [← lift_seq]
  apply below
  intro z p y v hz path
  obtain ⟨i, u, ret, ex⟩ := ((h.restore perm).compose_exit h).mp path
  obtain ⟨x, w, hx, old, done⟩ := h.saved_result hz
  change Ex (h.resume z) _ _ _ at ret
  rw [h.resume_eq hz] at ret
  obtain ⟨rfl, rfl⟩ := (done.2 _ _).mp ret
  exact (exits_ret_iff _).mpr ⟨rfl, unique_exit (one _ _ hx) ex old⟩

theorem kept
    (keep : ∀ x p, (x, p) ∈ P → ∀ y v, Ex (h.run x) p.1 y v →
      supp x ∪ supp p.1 ⊆ s ∪ supp y ∪ supp (v, p.2)) :
    KeepsNames s h.saved Prod.fst := by
  rintro z p ⟨x, w, hx, ex⟩
  have le := ex.supp_subset_union mt_noInvent (h.track_sup.apply x)
  rw [supp_prod, Finset.union_empty, Finset.union_assoc] at le
  have kept := keep _ _ hx _ _ ((h.track_result hx).lower ex).1
  exact (Finset.subset_union_left.trans le).trans
    (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) kept)

end
end SSA.LoopConversion.SilentTransfer.Proofs.LocalMap
