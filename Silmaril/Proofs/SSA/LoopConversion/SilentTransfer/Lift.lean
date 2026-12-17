module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Round

/-! Transport a square of typed, possibly threaded rounds through recording.
The exit is sequenced after the run comparison. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

noncomputable section

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (endH : Terminates J h)
  {s D : Finset A} {γ : (model A).env Γ} {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml}
  {P : Set ((model A).lab m × State A)}
theorem joined_lift {V : Type} (v : (model A).T V) :
    Pool.UniformSwap.Joined ∅ (Tree.thrF v : (thr A).Tr V) :=
  Pool.UniformSwap.ForkFree.joined (Machine.acts_thrF (fun _ eq => nomatch eq) v)

theorem joined_local (ph : h.Local) (γ : (model A).env Γ) (x : (model A).lab m) :
    Pool.UniformSwap.Joined ∅ (h.den γ x) := by
  rw [local_den ph]
  exact joined_lift _

include ve vt vu vh ph endH

/-- The fixed names may include more than the environment, if the
invariant and original round are specialized accordingly. -/
theorem at_entry (had : q ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (hp : supp q.1 ⊆ D)
    (hg : supp γ ⊆ s) (sd : s ⊆ D) (sub : P ⊆ postD J γ q.2) (perm : Respects s P) (mem : (x, q.1) ∈ P)
    (c : Arrow s (known P) (branch ((model A).lab k) (known P))) (body : c.run = t.den γ) :
    let old := (CTm.fix e t).den γ x
    let new := (h.ssubst (.fix e u)).den γ x
    (Ordered J (h.ssubst u) (t.ssubst (Labels.edge h)) → LeRet (model A).Mt (thr A).sem D new old q.1) ∧
    (Ordered J (t.ssubst (Labels.edge h)) (h.ssubst u) → Single J h →
      ((∀ x p, (x, p) ∈ P → ∀ y v, Ex (base h γ x) p.1 y v →
          supp x ∪ supp p.1 ⊆ s ∪ supp y ∪ supp (v, p.2)) ∨
        ∀ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) →
      LeRet (model A).Mt (thr A).sem D old new q.1) := by
  let a := convert ph vh endH hg sub
  let d := round (o := q.2) hg vu
  have ha : a.lift.run = h.den γ := (local_den ph.1).symm
  have heq : (a.lift.edge (V := (model A).lab k)).run = (Labels.edge (k := k) h).den γ := by
    rw [edge_den, ← ha]; rfl
  have f : (a.lift.seq d).run = (h.ssubst u).den γ := by
    funext b
    rw [CTm.den_ssubst_lab, ← ha]; rfl
  have g : (c.seq a.lift.edge).run = (t.ssubst (Labels.edge h)).den γ := by
    funext b
    rw [CTm.den_ssubst_lab, ← heq, ← body]; rfl
  have sx : Supports (↑D : Set A) (Tree.ret x : (thr A).Tr ((model A).lab m)) :=
    SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env)
  let E := PoolOrders.SC.Std.poolEq A
  have exit := CEqLab.refl (E := E) equivariantD16 Heap.w1 ve
  have orig := (exit.fix (CEqLab.refl equivariantD16 Heap.w1 vt) γ x q had D env hp).2.2.1.valid
  have next := ((exit.fix (CEqLab.refl equivariantD16 Heap.w1 vu)).slet
    (CEqLab.refl equivariantD16 Heap.w1 vh) γ x q had D env hp).2.2.1.valid
  have old : (CTm.fix e t).den γ x = Tree.bind (c.loop.run x) (e.den γ) := by
    change Tree.bind (Tree.dagger (t.den γ) x) _ = _
    rw [← body]; rfl
  have new : Tree.bind (h.den γ x) ((CTm.fix e u).den γ) =
      Tree.bind ((a.lift.seq d.loop).run x) (e.den γ) := by
    rw [← ha]
    exact (Tree.bind_assoc _ _ _).symm
  change ValidRuns _ _ _ _ _ (Tree.bind (h.den γ x) ((CTm.fix e u).den γ)) _ at next
  dsimp only
  rw [CTm.den_ssubst_lab, old, new]
  rw [old] at orig
  rw [new] at next
  have project := a.project
  rw [a.lift_proj] at project
  constructor
  · intro cmp
    have sq : Arrow.Below (a.lift.seq d) (c.seq a.lift.edge) := by
      intro U z p hs hz m
      obtain ⟨O, hm⟩ := sub m.1
      rw [f, g]
      exact cmp γ z (p, q.2.set O) hm U (Finset.union_subset (hg.trans hs) (SSA.Ref.supp_of_supports_ret hz)) m.2
    have pos := a.possible perm
    rw [a.lift_proj] at pos
    have le := Arrow.forward Prod.fst (fun _ _ _ => rfl) a.mem_proj a.save.lift (a.restore perm).lift
      a.lift c d (a.undo perm).1 project.1 pos sq D x q.1 sd sx ⟨mem, hp⟩
    exact le.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
      (thr A).sem_smul (e.funSupports_den γ) (hg.trans sd) next orig
  intro cmp one mode
  have sq : Arrow.Below (c.seq a.lift.edge) (a.lift.seq d) := by
    intro U z p hs hz m
    obtain ⟨O, hm⟩ := sub m.1
    rw [g, f]
    exact cmp γ z (p, q.2.set O) hm U (Finset.union_subset (hg.trans hs) (SSA.Ref.supp_of_supports_ret hz)) m.2
  have det : ∀ z p, (z, p) ∈ P → (model A).Mt.OneOut (a.run z) p.1 := by
    intro z p m
    obtain ⟨O, hm⟩ := sub m
    exact one γ z p.1 ⟨p.2, q.2.set O, hm⟩
  have cert := a.certain perm det
  rw [a.lift_proj] at cert
  have guard : KeepsNames s a.saved Prod.fst ∨ ∀ z, Pool.UniformSwap.Joined ∅
      ((((a.restore perm).lift.seq c).seq a.save.lift.edge).run z) := by
    rcases mode with keep | joined
    · exact .inl (a.kept keep)
    right
    intro z
    refine Pool.UniformSwap.joined_bind (Pool.UniformSwap.joined_bind (joined_lift _) ?_) ?_
    · intro x
      rw [body]
      exact joined x
    rintro (y | x)
    · exact Pool.UniformSwap.joined_ret _
    exact Pool.UniformSwap.joined_bind (joined_lift _) (fun _ => Pool.UniformSwap.joined_ret _)
  have le := Arrow.backward Prod.fst (fun _ _ _ => rfl) a.lift c d a.mem_proj a.save.lift (a.restore perm).lift
    (a.saved_perm perm) guard (a.undo perm).2 project.2 cert sq D x q.1 sd sx ⟨mem, hp⟩
  exact le.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr A).sem_smul (e.funSupports_den γ) (hg.trans sd) orig next

end
end SSA.LoopConversion.SilentTransfer.Proofs
