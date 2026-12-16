module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Complete

/-!
# The live segment of a lifted base tree

New lemmas for **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§4.5(ii). The segment can change the state but never the tokens. A move
before return works on any outbox with the same id and token.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X}
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable {v w : State S E}

theorem empty_step (empty : v.2.1.pool.dom = ∅) : ¬ (sys M sem E).step v w := by
  rintro ⟨_, st, _⟩
  exact Finset.notMem_empty _ (empty ▸ st.mem_pool)

theorem empty_finish (empty : v.2.1.pool.dom = ∅) (r : (sys M sem E).SReach v w) : v = w := by
  rcases r.cases_head with e | ⟨_, st, _⟩
  · exact e
  · exact (empty_step empty st).elim

omit [∀ k, Nominal A (S.Ret k)] in
theorem move_out {σ : Cfg A S W F X} {g g' : Part A W F} {l : MvLbl A W F X}
    (act : Move sem (Cfg.one T t c p o) g l σ g') :
    ∃ T', σ = Cfg.one T' t c p o ∧ ∀ x z, Move sem (Cfg.oneRet (S := S) T t x z o)
      g l (Cfg.oneRet T' t x z o) g' := by
  cases act with
  | quiet eq => exact ⟨T, rfl, fun _ _ => .quiet eq⟩
  | node h dis =>
    exact ⟨_, rfl, fun _ _ => .node h (by simpa [Cfg.one, Cfg.oneRet] using dis)⟩
  | cont hit _ _ => cases hit

theorem base_step (st : (sys M sem E).step (D, Cfg.one T t (Tree.thrF b) p o, q) w) :
    (∃ x, b = Tree.ret x ∧ w.2 = (Cfg.oneRet T t x p o, q)) ∨
    ((segSys M sem E t).step (D, Cfg.one T t (Tree.thrF b) p o, q) w ∧
      ∃ (d : Tree S.R X) (h : W), w.2 = (Cfg.one T t (Tree.thrF d) (h, p.2) o, q)) := by
  cases st with
  | @mk _ _ _ _ i B N z fit step fresh =>
    obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
    rcases Tree.cases b with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.thrF_bot] at step
      exact (step.not_bot (FMap.val_single_self ..)).elim
    · rw [Tree.thrF_ret] at step
      obtain ⟨_, _, rfl⟩ := step.ret_inv (FMap.val_single_self ..)
      exact .inl ⟨x, rfl, by rw [Cfg.one_dropThr_putOut]⟩
    · rw [Tree.thrF_node] at step fit ⊢
      refine .inr ⟨⟨_, _, _, _, z, B, N, FMap.val_single_self .., fit, step, fresh, rfl, rfl⟩, ?_⟩
      obtain ⟨_, _, y, _, h, _, _, _, _, _, rfl⟩ := step.base_inv (FMap.val_single_self ..)
      exact ⟨κ y, h, by rw [Cfg.one_setThr']⟩

theorem shape (run : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v) :
    v.2.1.pool.dom = ∅ ∨
      (segSys M sem E t).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v ∧
        ∃ (T' : Tbl A W F) (d : Tree S.R X) (h : W), v.2.1 = Cfg.one T' t (Tree.thrF d) (h, p.2) o := by
  induction run with
  | refl => exact .inr ⟨.refl _, T, b, p.1, rfl⟩
  | @tail v w _ tr ih =>
    obtain ⟨K, σ, r⟩ := v
    rcases ih with empty | ⟨seg, U, d, h, rfl⟩
    · rcases tr with st | ⟨_, mv⟩
      · exact (empty_step empty st).elim
      · exact .inl ((congrArg FMap.dom (move_pool mv)).trans empty)
    rcases tr with st | ⟨_, mv⟩
    · rcases base_step st with ⟨_, _, eq⟩ | ⟨step, e, h', eq⟩
      · exact .inl (by rw [eq]; rfl)
      · exact .inr ⟨seg.trans (.step step), U, e, h', congrArg Prod.fst eq⟩
    · refine .inr ⟨seg.trans (.move mv), ?_⟩
      cases mv with
      | mk _ _ act _ _ =>
        obtain ⟨U', eq, _⟩ := move_out act
        exact ⟨U', d, h, eq⟩

theorem finish_shape (run : (sys M sem E).SReach v w) (empty : w.2.1.pool.dom = ∅)
    (live : v.2.1 = Cfg.one T t (Tree.thrF b) p o) :
    ∃ x h K, w.2 = (Cfg.oneRet T t x (h, p.2) o, v.2.2) ∧
      (segSys M sem E t).Reach v (K, Cfg.one T t (Tree.ret x) (h, p.2) o, v.2.2) := by
  induction run using Relation.ReflTransGen.head_induction_on generalizing p b with
  | refl => exact (Finset.singleton_ne_empty t ((congrArg (fun σ => σ.pool.dom) live).symm.trans empty)).elim
  | @head v u step tail ih =>
    obtain ⟨K, σ, r⟩ := v
    change σ = _ at live
    subst σ
    rcases base_step step with ⟨x, rfl, eq⟩ | ⟨st, d, h, eq⟩
    · have done := empty_finish (by rw [eq]; rfl) tail
      subst w
      refine ⟨x, p.1, K, eq, ?_⟩
      rw [Tree.thrF_ret]
      exact .refl _
    · obtain ⟨x, h', K', final, reach⟩ := ih (congrArg Prod.fst eq)
      rw [show u.2.2 = r from congrArg Prod.snd eq] at final reach
      exact ⟨x, h', K', final, (Sys.Reach.step st).trans reach⟩

end SSA.Refinement.DeterministicPools.Proofs
