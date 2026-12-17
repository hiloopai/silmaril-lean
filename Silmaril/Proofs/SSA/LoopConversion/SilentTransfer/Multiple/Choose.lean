module

public import Silmaril.SSA.Refinement.UniformSwap.RankAdvance.Thms
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Round

/-! Select a private exit preserving a well-founded mark test and
replay the same exit in another fitting pool of Neel Krishnaswami's machine. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

abbrev Scene (A Y : Type) [DecidableEq A] [Infinite A] := Cfg A (model A).sig (Heap A) (thr A).Fml Y
abbrev Watch (A Y : Type) [DecidableEq A] [Infinite A] := Pool.Env A (Heap A) (thr A).Fml Y
abbrev system (E : Watch A Y) := sys (model A).Mt (thr A).sem E

variable {D : Finset A} {E : Watch A Y} [MulAction (FinPerm A) E.Q] {q : E.Q} {σ : Scene A Y}
  {t : A} {c : (model A).T X} {p : State A} {f : X → (thr A).Tr Y} {k : Test}

theorem pers (a : (model A).sig.Act) : (model A).Mt.PersAct a :=
  Designated.Ref.Model.mt_persAct Std.localActD16 Heap.w1 a

theorem change_names (kn : Known E D σ q) (U : Finset A) :
    Sys.MarkRank.Below (system E) (D, σ, q) (system E) (U, σ, q) := by
  intro k yes
  have higher := below_of_sim (more_sim Heap.w1 mt_equivariant (thr A).sem_smul kn.env (D ∪ U))
    (moreRel_one kn Finset.subset_union_left) k yes
  exact below_of_sim fewer_sim (x := (D ∪ U, σ, q)) (y := (U, σ, q)) ⟨Finset.subset_union_right, rfl⟩ k higher

theorem choose_exit (all : Complete c p.1) (av : Avoids (∅ : Finset A) c)
    (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (ht : σ.pool.val t = some (Tree.bind (Tree.thrF c) f, p)) (yes : Pass (system E) k (D, σ, q)) :
    ∃ x v, Ex c p.1 x v ∧ ∀ U, Pass (system E) k (U, σ.setThr t (f x) (v, p.2), q) := by
  obtain ⟨w, tok⟩ := p
  refine all.induct (fun c w => ∀ {D σ}, Known E D σ q → GoodRev (model A).Mt (thr A).sem D σ (E.part q) →
    σ.pool.val t = some (Tree.bind (Tree.thrF c) f, (w, tok)) → Pass (system E) k (D, σ, q) →
    ∃ x v, Ex c w x v ∧ ∀ U, Pass (system E) k (U, σ.setThr t (f x) (v, tok), q)) av ?_ ?_ kn gd ht yes
  · intro x w D σ kn _ ht yes
    rw [Tree.thrF_ret, Tree.ret_bind] at ht
    refine ⟨x, w, (exits_ret_iff _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [Cfg.setThr_self ht]
    exact fun U => change_names kn U k yes
  rintro ⟨i, a⟩ κ w hc avoid ih D σ kn gd ht yes
  rw [Tree.thrF_node, Tree.bind_node] at ht
  have stable := hc.confined.1.node.1
  obtain ⟨_, st, pass⟩ := UniformSwap.advance_test Heap.w1 pers mt_equivariant mt_noInvent
    (thr A).sem_smul stable.localAct (finiteBranching Y) (fun _ _ _ => Store.bridge.i0 _ _) kn gd ht k yes
  have next := kn.step Heap.w1 st.step
  have good := st.step.goodRev gd
  obtain ⟨z, e, B, b, u, v, _, _, hj, act, after, _, rfl⟩ := st.inv ht
  obtain ⟨O, eq, hit, sub, _⟩ := show (model A).Mt.ActStep _ _ _ _ _ from act
  obtain rfl := (stable.preserves eq hit sub).1
  have out : (model A).Mt.LOut i a w ∅ b v :=
    ⟨hc.ok, Finset.disjoint_empty_left _, _, _, _, hj.1, act, after⟩
  obtain ⟨_, j, solo⟩ := out.move Heap.w1 stable.localAct (join_emp w) (Finset.disjoint_empty_left _)
  rw [join_func j (join_emp v)] at solo
  obtain ⟨x, v', ex, done⟩ := ih b v solo next good (FMap.val_insert_self ..) pass
  rw [Cfg.setThr_setThr] at done
  exact ⟨x, v', (exNode avoid).mpr ⟨b, v, solo, ex⟩, done⟩

theorem replay_exit {x : X} {v : Heap A} (all : Complete c p.1) (av : Avoids (∅ : Finset A) c)
    (kn : Known E D σ q) (gd : GoodRev (model A).Mt (thr A).sem D σ (E.part q))
    (ht : σ.pool.val t = some (Tree.bind (Tree.thrF c) f, p)) (ex : Ex c p.1 x v) :
    (system E).SReach (D, σ, q) (D, σ.setThr t (f x) (v, p.2), q) := by
  obtain ⟨w, tok⟩ := p
  refine all.induct (fun c w => ∀ {σ}, Known E D σ q → GoodRev (model A).Mt (thr A).sem D σ (E.part q) →
    σ.pool.val t = some (Tree.bind (Tree.thrF c) f, (w, tok)) → Ex c w x v →
    (system E).SReach (D, σ, q) (D, σ.setThr t (f x) (v, tok), q)) av ?_ ?_ kn gd ht ex
  · intro y w σ _ _ ht ex
    rw [Tree.thrF_ret, Tree.ret_bind] at ht
    obtain ⟨_, rfl, rfl⟩ := (exits_ret_iff _).mp ex
    rw [Cfg.setThr_self ht]
    exact .refl
  rintro ⟨i, a⟩ κ w hc avoid ih σ kn gd ht ex
  rw [Tree.thrF_node, Tree.bind_node] at ht
  obtain ⟨b, r, solo, tail⟩ := (exNode avoid).mp ex
  have out : (model A).Mt.LOut i a w ∅ b r :=
    ⟨hc.ok, Finset.disjoint_empty_left _, _, _, _, join_emp w, solo, join_emp r⟩
  obtain ⟨_, fit⟩ := gd.fits
  obtain ⟨U, st, sub, bound, _⟩ := SStep.front Heap.w1 mt_noInvent (thr A).sem_smul
    hc.confined.1.node.1.localAct kn fit ht out (Finset.disjoint_empty_left _)
  have eq : U = D := Finset.Subset.antisymm (by simpa using bound) sub
  subst U
  have done := ih b r solo (kn.step Heap.w1 st.step) (st.step.goodRev gd) (FMap.val_insert_self ..) tail
  rw [Cfg.setThr_setThr] at done
  exact done.head st.step

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
