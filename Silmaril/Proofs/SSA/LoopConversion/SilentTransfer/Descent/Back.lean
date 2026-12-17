module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Origin

/-! Project actual feedback in Neel Krishnaswami's model through the write
history. Use his validity on runs to compose three exact postconditions. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC.Std
open Pool.UniformSwap.Contact.Descendants
open scoped Pointwise ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y] [Nominal A Z]
  {s D : Finset A} {P : Set (X × State A)} {Q : Set (Y × State A)}

namespace Arrow
variable (c : Arrow s (known P) (branch Z (known P)))

abbrev BackOne := Back (model A).Mt (thr A).sem s c.run 1

private theorem once (x : X) : Tree.rounds c.run 1 x = c.run x := by
  rw [Tree.rounds]
  have e : Sum.elim (fun z : Z => Tree.ret (.inl z)) (Tree.rounds c.run 0) = Tree.ret := by
    funext z
    cases z <;> rfl
  rw [e, Tree.bind_ret]

theorem checkBack {x y : X × State A} {R : Set (X × State A)} (b : c.BackOne x y)
    (v : ∀ D, s ⊆ D → Supports (↑D : Set A) (Tree.ret x.1 : (thr A).Tr X) → supp x.2 ⊆ D →
      ValidRuns (model A).Mt (thr A).sem (fun _ => sumPost Set.univ R) (fun _ => ∅) D (c.run x.1) x.2) :
    y ∈ R := by
  obtain ⟨E, act, D, q, t, T, o, ⟨U, σ, r⟩, bound, st, fit, path, out⟩ := b
  rw [c.once] at fit path
  obtain ⟨base, arg⟩ := Finset.union_subset_iff.mp bound
  have h := v D base (Machine.supports_ret_of_supp arg) st.part
  exact ((h.runs E D q t T o subset_rfl st (stopOk_empty _) fit U σ r path).out t _ _ out).2

/-- The reachable right returns themselves form a postcondition. -/
theorem validBack {x : X} {p : State A} (base : s ⊆ D) (hx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr X))
    (mem : (x, p) ∈ known P D) :
    ValidRuns (model A).Mt (thr A).sem (fun U => sumPost Set.univ {z ∈ known P U | c.BackOne (x, p) z})
      (fun _ => ∅) D (c.run x) p := by
  have v := (c.safe D x p base hx mem).validRuns (fun _ _ h => (branch Z (known P)).monotone h)
    (fun _ _ _ => subset_rfl)
  refine ⟨v.sup, ?_⟩
  intro E act U q t T o sub st sp fit K σ r path
  have ok := v.runs E U q t T o sub st sp fit K σ r path
  refine ⟨ok.nofault, ?_, ok.stop⟩
  rintro i (a | y) w out
  · exact ok.out i _ _ out
  obtain ⟨rfl, hm⟩ := ok.out i _ _ out
  refine ⟨rfl, hm, E, act, U, q, i, T, o, (K, σ, r),
    (Finset.union_subset base (SSA.Ref.supp_of_supports_ret hx)).trans sub, st, ?_, ?_, out⟩
  · rwa [c.once]
  · rwa [c.once]

end Arrow

namespace LocalMap

variable (a : LocalMap s P Q) (perm : Respects s P)
  (c : Arrow s (known P) (branch Z (known P)))

private theorem retValid {V : Type} [Nominal A V] {v : V} {p : State A} {B : Set (V × State A)}
    (h : Supports (↑D : Set A) (Tree.ret v : (thr A).Tr V)) (m : (v, p) ∈ B) :
    ValidRuns (model A).Mt (thr A).sem (fun _ => B) (fun _ => ∅) D (Tree.ret v) p :=
  (safeD_retRev h m).validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

/-- A true recorded backedge always comes from an original backedge.
Its witness can use a different observer. -/
theorem back_origin (x₀ : X) {z w : Snapshot A X Y} (hz : z ∈ a.saved)
    (path : (a.instrument perm c).BackOne z w) :
    w ∈ a.saved ∧ c.BackOne (a.origin x₀ z) (a.origin x₀ w) := by
  let R : Set (Snapshot A X Y) := {v | v ∈ a.saved ∧ c.BackOne (a.origin x₀ z) (a.origin x₀ v)}
  apply (a.instrument perm c).checkBack (R := R) path
  intro D base hx hp
  let b := a.restore perm
  have restore := b.validEx base hx ⟨hz, hp⟩
  let f := a.save.lift.edge (V := Z)
  have seq : a.instrument perm c = b.lift.seq (c.seq f) := Arrow.assoc _ _ _
  rw [seq]
  have pers := Designated.Ref.Model.mt_persAct (I := model A) Std.localActD16 Heap.w1
  apply ValidRuns.bind Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul (c.seq f).sup base restore
  intro U x p sub sx e
  have orig := a.recorded_origin x₀ hz
  have ret : Ex (a.resume z.1) z.2.1 x p.1 := e.1.1
  rw [a.resume_eq hz] at ret
  obtain ⟨hx, hy⟩ := ((a.readBack orig).2 _ _).mp ret
  have src : (x, p) = a.origin x₀ z := Prod.ext hx (Prod.ext hy (e.1.2.trans orig.2.2))
  have vm := c.validBack (base.trans sub) sx ⟨src.symm ▸ orig.1, e.2⟩
  apply ValidRuns.bind Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul f.sup (base.trans sub) vm
  rintro V (y | y) r ext sy out
  · exact retValid (supports_ret_inl.mpr (supports_ret_inl.mp sy)) trivial
  have save := a.save.validEx ((base.trans sub).trans ext) (supports_ret_inr.mp sy) out.1
  apply ValidRuns.bind Heap.w1 pers mt_equivariant mt_noInvent (thr A).sem_smul
    (sd := s) (fun π _ u => Tree.smul_ret π _) ((base.trans sub).trans ext) save
  intro _ u r' _ su ex
  apply retValid (supports_ret_inr.mpr su)
  have next : a.From (u, r') (y, r) := ⟨out.1.1, ex.1⟩
  refine ⟨a.mem_saved next, ?_⟩
  rw [← src, a.origin_eq x₀ next]
  exact out.2

end LocalMap
end
end SSA.LoopConversion.SilentTransfer.Proofs
