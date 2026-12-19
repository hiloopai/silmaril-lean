module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Defs
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Round
import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifHalves.Thms

/-! The one-way stage of Neel Krishnaswami’s standard SC proof
applied to a recorded private conversion. Independent proof for case (c).
See [the notice](../../../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../../../docs/ssa/ssa-v2/comparisons/loop-directional.md). -/

namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 localActD16 tokNamed)
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

-- Krishnaswami's stage hypotheses hold independently of the reverse square.
private theorem project_le {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]
    {P : Set (X × State A)} {Q : Post A Z} {s : Finset A}
    (c : Arrow s (known P) (branch Y (known P))) (d : Arrow s Q (branch Y Q))
    (f : X → Z) (hs : FunSupports (↑s : Set A) f)
    (mem : ∀ D x p, (x, p) ∈ known P D → (f x, p) ∈ Q D) (perm : Respects s P)
    (sq : Arrow.Below (c.seq (Arrow.projection f hs mem).edge) ((Arrow.projection f hs mem).seq d)) :
    Arrow.Below c.loop ((Arrow.projection f hs mem).seq d.loop) := by
  have fw := V7f394f5c.SC.Std.stageFwdOk_std P Q s c.run d.run f
    (fun E _ G Rs F Jr => V7f394f5c.SC.Pool.fwdMoveOk E Heap.dom G Rs F (Sum.map id f) (Tree.go c.run) Jr)
    (fun _ _ _ _ _ _ => V7f394f5c.SC.Pool.fwdRunOk_of V7f394f5c.SC.Pool.s4KeepOk)
  have loc := Model.mt_localAct (I := model A) localActD16 Heap.w1
  have inf := V76b54c82.SC.Pool.stageInfOk_of loc (tokNamed A)
    (V76b54c82.SC.Pool.stageFwdInfOk_of_fwd fw) (V76b54c82.SC.Std.stageBackInfOk_std P Q s c.run d.run f)
  have div := V76b54c82.SC.Pool.stageDivOk_of loc (tokNamed A) V76b54c82.SC.Pool.stageLeftOk
    fw (V76b54c82.SC.Std.stageBackDivOk_std P Q s c.run d.run f)
  have H : UnifHypRev (model A).Mt (thr A).sem (known P) Q s c.run d.run f :=
    ⟨Heap.w1, Model.mt_persAct localActD16 Heap.w1, mt_equivariant, mt_noInvent,
      (thr A).sem_smul, fun _ _ u => (known P).monotone u, fun _ _ u => Q.monotone u,
      c.sup, d.sup, hs, c.safe, d.safe, mem⟩
  let k := Arrow.projection f hs mem
  have map : (k.edge (V := Y)).run = Tree.rmap f := by
    funext z
    cases z with
    | inl _ => rfl
    | inr _ => exact Tree.ret_bind _ _
  intro D x p sub hx adm
  change LeRet _ _ _ _ (Tree.bind (Tree.ret (f x)) _) _
  rw [Tree.ret_bind]
  refine V76b54c82.SC.Pool.LeRet.unif_runs_of_stage H.runs perm inf div ?_ sub hx adm
  intro U y q i hy hyq
  have b := sq U y q i hy hyq
  change LeRet _ _ _ (Tree.bind _ k.edge.run) (Tree.bind (Tree.ret (f y)) d.run) _ at b
  rwa [Tree.ret_bind, map] at b

-- The chosen conversion can be undone. On reexecution, uniqueness
-- bounds every outcome by the one originally recorded.
private theorem recorded_le {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]
    {P : Set (X × State A)} {Q : Set (Z × State A)} {s : Finset A}
    (a : LocalMap s P Q) (perm : Respects s P)
    (c : Arrow s (known P) (branch Y (known P))) (d : Arrow s (known Q) (branch Y (known Q)))
    (one : ∀ x p, (x, p) ∈ P → (model A).Mt.OneOut (a.run x) p.1)
    (sq : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d)) :
    Arrow.Below c.loop (a.lift.seq d.loop) := by
  let r := (a.restore perm).lift
  let b := (r.seq c).seq a.save.lift.edge
  have side := (a.project.2.tag (V := Y)).pre (r.seq c)
  rw [Arrow.edge_seq, ← Arrow.assoc, Arrow.assoc r c a.lift.edge] at side
  have step := (a.certain perm one).post d
  rw [Arrow.assoc] at step
  have cmp : Arrow.Below (b.seq a.proj.lift.edge) (a.proj.lift.seq d) :=
    side.trans ((sq.pre r).trans step)
  have upright : Arrow.Below b.loop (a.proj.lift.seq d.loop) := by
    rw [a.lift_proj] at cmp ⊢
    exact project_le b d Prod.fst (fun _ _ _ => rfl) a.mem_proj (a.saved_perm perm) cmp
  have old := ((a.undo perm).2.post c).feedback
  rw [Arrow.ident_seq, Arrow.assoc, Arrow.roll] at old
  have new := a.project.2.post d.loop
  rw [Arrow.assoc] at new
  exact old.trans ((upright.pre a.save.lift).trans new)

variable {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

-- Derive both endpoint typings without using either round inequality.
public theorem loop_refl
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (.fix e t) J ∧
      CEqLab (PoolOrders.SC.Std.poolEq A) L (h.ssubst (.fix e u)) (h.ssubst (.fix e u)) J := by
  let exit := CEqLab.refl (E := PoolOrders.SC.Std.poolEq A) equivariantD16 Heap.w1 ve
  refine ⟨exit.fix (CEqLab.refl equivariantD16 Heap.w1 vt), ?_⟩
  intro γ x p mem D env hp
  rw [← CTm.den_slet_beta]
  exact ((exit.fix (CEqLab.refl equivariantD16 Heap.w1 vu)).slet
    (CEqLab.refl equivariantD16 Heap.w1 vh)) γ x p mem D env hp

/-- Every original loop observation is possible after conversion. Only
the original-to-converted inequality is required for the rounds. -/
public theorem backward_of_single
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
    (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h) (one : Single J h)
    (sq : Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u)) :
    Ordered J (.fix e t) (h.ssubst (.fix e u)) := by
  intro γ x q had D env hp
  let s := supp (𝔸 := A) γ
  let a := convert (o := q.2) ph vh ends (s := s) subset_rfl subset_rfl
  let c := round (o := q.2) (s := s) subset_rfl vt
  let d := round (o := q.2) (s := s) subset_rfl vu
  have ha : a.lift.run = h.den γ := (local_den ph.1).symm
  have heq : (a.lift.edge (V := (model A).lab k)).run = (Labels.edge (k := k) h).den γ := by
    rw [edge_den, ← ha]; rfl
  have below : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d) := by
    rintro U y p sub hy ⟨⟨O, mem⟩, hpart⟩
    have le := sq γ y (p, q.2.set O) mem U (Finset.union_subset sub (SSA.Ref.supp_of_supports_ret hy)) hpart
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, ← heq, ← ha] at le
    exact le
  have det : ∀ y p, (y, p) ∈ postD J γ q.2 → (model A).Mt.OneOut (a.run y) p.1 := by
    rintro y p ⟨O, mem⟩
    exact one γ y p.1 ⟨p.2, q.2.set O, mem⟩
  have le := recorded_le a (respects subset_rfl) c d det below
  have sd := Finset.subset_union_left.trans env
  have cmp := le D x q.1 sd (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)) ⟨entry had, hp⟩
  obtain ⟨old, new⟩ := loop_refl ve vt vu vh
  have orig := (old γ x q had D env hp).2.2.1.valid
  have next := (new γ x q had D env hp).2.2.1.valid
  have target : (h.ssubst (.fix e u)).den γ x = Tree.bind ((a.lift.seq d.loop).run x) (e.den γ) := by
    rw [CTm.den_ssubst_lab, ← ha]
    exact (Tree.bind_assoc _ _ _).symm
  rw [target] at next ⊢
  exact cmp.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr A).sem_smul (e.funSupports_den γ) sd orig next

end
end SSA.LoopConversion.SilentTransfer.Proofs
