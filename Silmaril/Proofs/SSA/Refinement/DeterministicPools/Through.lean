module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Replay

/-! Prescribed base completions for Neel Krishnaswami's §7.14 (T1).
See the [guide](../../../../../docs/ssa/ssa-v2/comparisons/deterministic-through.md). -/

public section

universe u

namespace SSA.Refinement.DeterministicPools.Proofs

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F} {b : Tree S.R X}

variable (hw : NomSepAlg.W1 A W) (hm : Machine.Acts M.PersAct b) (he : M.Equivariant)
  (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hm hi hs in
/-- An interactive completion entails an exit of the base body on its owned world.
Only actions occurring in the tree must be persistent. -/
theorem exit_of_interaction (hb : Supports (↑D : Set A) b) (nf : ¬ M.Faults b p.1)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    {σ : Cfg A S W F X} {q' : E.Q} (endRun : Ends M sem E D (Cfg.one T t b.thrF p o) q σ q') :
    ∃ B x h, M.Exits b p.1 B x h := by
  obtain ⟨empty, K, run⟩ := endRun
  suffices ∀ v, (sys M sem E).Reach (D, Cfg.one T t b.thrF p o, q) v →
      v.2.1.pool.dom = ∅ → ∃ B x h, M.Exits b p.1 B x h from this _ run empty
  intro v pre
  induction pre with
  | refl => exact fun e => (Finset.singleton_ne_empty t e).elim
  | @tail v w run tr ih =>
    intro empty
    rcases tr with step | ⟨_, mv⟩
    · rcases shape run with done | ⟨seg, U, d, h, live⟩
      · exact ih done
      obtain ⟨x, h', _, _, tail⟩ := finish_shape (Relation.ReflTransGen.single step) empty live
      obtain ⟨B, _, out⟩ := output hw hm hi hs st hb fit nf (seg.trans tail)
      exact ⟨B, x, h', out.exit⟩
    · exact ih ((congrArg FMap.dom (move_pool mv)).symm.trans empty)

omit [∀ k, Nominal A (S.Arg k)] in
/-- Totality supplies an autonomous clean return for the lifted base tree. -/
theorem clean_of_total (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D b.thrF p)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q)) :
    ∃ K z r, (sys M sem E).SReach (D, Cfg.one T t b.thrF p o, q) (K, Cfg.oneRet T t z r o, q) := by
  obtain ⟨⟨K, v⟩, run, empty⟩ := complete total subset_rfl st (stopOk_empty o) fit (.refl _)
  obtain ⟨x, h, _, eq, _⟩ := finish_shape run empty rfl
  exact ⟨K, x, (h, p.2), eq ▸ run⟩

include hw hm he hi hs in
/-- Replay beside the original observer from any prescribed autonomous completion. -/
theorem shown_of_solo (hb : Supports (↑D : Set A) b) (one : M.OneOut b p.1)
    (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D b.thrF p)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    {K : Finset A} {σ : Cfg A S W F X}
    (run : (sys M sem E).SReach (D, Cfg.one T t b.thrF p o, q) (K, σ, q))
    (empty : σ.pool.dom = ∅) :
    ShLeB387 M sem E D (D, Cfg.one T t b.thrF p o, q) (K, σ, q) := by
  let src : Source M sem E D T t b p o q :=
    ⟨st, hb, one, fit, fun _ r => complete total subset_rfl st (stopOk_empty o) fit r⟩
  have rel : Replay src (D, Cfg.one T t b.thrF p o, q) (K, σ, q) :=
    ⟨.refl _, _, run, empty, .refl _⟩
  have reach : ∀ u v u', Replay src u v → (sys M sem E).Reach u u' →
      ∃ v', (sys M sem E).Reach v v' ∧ Replay src u' v' := by
    intro u v u'
    apply Sys.reach_of
    rintro _ v _ h (step | ⟨_, mv⟩)
    · exact ⟨v, .refl _, replay_step hw hm hi hs src h step⟩
    · obtain ⟨_, _, mv', _, next⟩ := replay_move hw hm he hi hs src h mv
      exact ⟨_, .move mv', next⟩
  constructor
  · rintro Φ d shown ⟨u, pre, hΦ, div⟩
    have nd : d ≠ true := fun e =>
      (total E D q t T o (Set.mem_univ _) subset_rfl st (stopOk_empty o) fit u.2.2).1
        ⟨_, _, pre, div e⟩
    obtain ⟨v, tail, _, w, finish, _, eq⟩ := reach _ _ _ rel pre
    obtain ⟨π, fix, same⟩ := eq.symm
    refine ⟨v, tail, ⟨π, fix, same.symm ▸ ?_⟩, fun e => (nd e).elim⟩
    rcases shown.1 _ _ hΦ with done | all
    · exact empty_finish done finish ▸ hΦ
    · have e := sreach_env finish
      change Φ (w.2.1, w.2.2)
      rw [e]
      exact all _
  · intro inf
    refine Sys.inf_of reach ?_ rel inf
    intro _ v _ h mv
    obtain ⟨_, v', mv', mark, next⟩ := replay_move hw hm he hi hs src h mv
    exact ⟨v, v', .refl _, mark rfl ▸ mv', next⟩

end SSA.Refinement.DeterministicPools.Proofs
