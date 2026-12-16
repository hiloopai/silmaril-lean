module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Replay

/-!
# The deterministic upper bound is rigid

New proof of **Neel Krishnaswami**'s sketch in *ssa-v2*,
`notes/concurrent/refinement.md` §4.5(ii). Undo a final permutation
on the whole finite witness. For infinite interaction use marked
coinduction, with no choice of names fresh for an infinite set.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {u v w : State S E} {L : Set (Tree (thrSigF A F S).R X)}

include hE hsem in
private theorem rename_first (known : Known E D (Cfg.one T t c p o) q)
    (run : (sys M sem E).SReach (D, Cfg.one T t c p o, q) v) (empty : v.2.1.pool.dom = ∅)
    (tail : (sys M sem E).Reach v w) (same : Renamed D w.2 u.2) :
    ∃ v' K, (sys M sem E).SReach (D, Cfg.one T t c p o, q) v' ∧ v'.2.1.pool.dom = ∅ ∧
      (sys M sem E).Reach v' (K, u.2) := by
  obtain ⟨π, fix, eq⟩ := same
  have sim := sys_smul hE hsem known.env fix
  have first : (sys M sem E).SReach (D, Cfg.one T t c p o, q) (stSmul π v) := by
    clear empty tail
    induction run with
    | refl =>
      simp only [stSmul, FinPerm.map_eq_of_fixes fix, known.pool π fix, known.state π fix]
      exact .refl
    | tail _ st ih =>
      obtain ⟨_, step, rfl⟩ := sim.step _ _ _ rfl st
      exact ih.tail step
  refine ⟨stSmul π v, w.1.map π.toEmbedding, first, ?_, ?_⟩
  · change (π • v.2.1).pool.dom = ∅
    rw [Cfg.smul_pool, FMap.smul_dom, empty, Finset.map_empty]
  · obtain ⟨_, r, rfl⟩ := sim.reach (R := fun u v => v = stSmul π u) rfl tail
    rw [← eq]
    exact r

include hW hM hI hsem in
/-- A common concrete result before the observer moves. The upper
witness is an exit on the owned state with its private names fresh for
the start. This part needs neither determinism nor machine equivariance. -/
theorem finish (hb : Supports (↑s : Set A) b) (nf : ¬ M.Faults b p.1)
    (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ B x h K K', M.Exits b p.1 B x h ∧ Disjoint B D ∧
      (sys M sem E).SReach (D, Cfg.one T t c p o, q) (K, Cfg.oneRet T t x (h, p.2) o, q) ∧
      (sys M sem E).SReach (D, Cfg.one T t (Tree.thrF b) p o, q) (K', Cfg.oneRet T t x (h, p.2) o, q) := by
  obtain ⟨K, K', σ, empty, low, up⟩ := common_end le.shows (le.runTotal rfl total) sub st stop fit
  obtain ⟨x, h, _, eq, seg⟩ := finish_shape up empty rfl
  obtain ⟨B, _, out⟩ := output hW hM hI hsem st (hb.mono sub) (fits_one_iff.mp fit) nf seg
  have e : σ = Cfg.oneRet T t x (h, p.2) o := congrArg Prod.fst eq
  subst σ
  exact ⟨B, x, h, K, K', out.exit, out.fresh.mono_right out.sub, low, up⟩

include hW hM hE hI hsem in
theorem schedules (hc : Supports (↑s : Set A) c) (hb : Supports (↑s : Set A) b)
    (det : M.OneOut b p.1) (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q)) :
    let U := sys M sem E
    let upper := (D, Cfg.one T t (Tree.thrF b) p o, q)
    let lower := (D, Cfg.one T t c p o, q)
    (∀ u, U.Reach upper u → ∃ w v K, U.SReach u w ∧ w.2.1.pool.dom = ∅ ∧
      U.SReach lower v ∧ v.2.1.pool.dom = ∅ ∧ U.Reach v (K, w.2)) ∧
    (U.Inf upper → ∃ v, U.SReach lower v ∧ v.2.1.pool.dom = ∅ ∧ U.Inf v) := by
  let src : Source M sem E D T t b p o q :=
    ⟨st, hb.mono sub, det, fit, fun _ r => complete total sub st stop fit r⟩
  obtain ⟨K, K', σ, empty, low, up⟩ := common_end le.shows (le.runTotal rfl total)
    sub st stop (fits_one_iff.mp fit)
  have rel : Replay src (D, Cfg.one T t (Tree.thrF b) p o, q) (K, σ, q) :=
    ⟨.refl _, (K', σ, q), up, empty, .refl _⟩
  have reach : ∀ u v u', Replay src u v → (sys M sem E).Reach u u' →
      ∃ v', (sys M sem E).Reach v v' ∧ Replay src u' v' := by
    intro u v u'
    apply Sys.reach_of
    rintro _ v _ h (step | ⟨_, mv⟩)
    · exact ⟨v, .refl _, replay_step hW hM hI hsem src h step⟩
    · obtain ⟨_, _, mv', _, next⟩ := replay_move hW hM hE hI hsem src h mv
      exact ⟨_, .move mv', next⟩
  constructor
  · intro u run
    obtain ⟨_, tail, _, w, finish, he, eq⟩ := reach _ _ _ rel run
    obtain ⟨v, B, first, endv, last⟩ :=
      rename_first hE hsem (st.known (hc.mono sub)) low empty tail eq.symm
    exact ⟨w, v, B, finish, he, first, endv, last⟩
  · intro inf
    refine ⟨_, low, empty, Sys.inf_of reach ?_ rel inf⟩
    intro _ v _ h mv
    obtain ⟨_, v', mv', mark, next⟩ := replay_move hW hM hE hI hsem src h mv
    exact ⟨v, v', .refl _, mark rfl ▸ mv', next⟩

include hW hM hE hI hsem in
theorem reverse (hc : Supports (↑s : Set A) c) (hb : Supports (↑s : Set A) b)
    (det : M.OneOut b p.1) (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p) :
    NoFault.On M sem {Observations.dead} L Sp s (Tree.thrF b) c p := by
  refine ⟨le.right, le.left, ?_⟩
  intro E _ D q t T o sub st stop fit
  obtain ⟨finite, infinite⟩ := schedules hW hM hE hI hsem hc hb det total le sub st stop fit
  have avoid := total E D q t T o (Set.mem_univ _) sub st stop fit
  refine ⟨⟨?_, ?_, fun r dv => ((avoid r).1 dv).elim, ?_⟩, ?_⟩
  · rintro σ r ⟨he, _, run⟩
    obtain ⟨w, _, _, done, _, low, _, tail⟩ := finite _ run
    have eq := empty_finish he done
    subst w
    exact ⟨he, _, low.reach.trans tail⟩
  · rintro r ⟨_, _, run⟩
    obtain ⟨⟨_, σ, r'⟩, _, _, done, _, low, _, tail⟩ := finite _ run
    have eq : r' = r := sreach_env done
    subst r'
    exact ⟨_, σ, low.reach.trans tail⟩
  · intro hi
    obtain ⟨_, run, _, inf⟩ := infinite hi
    exact .of_reach run.reach inf
  · rintro _ rfl r dead
    exact ((avoid r).2 dead).elim

end SSA.Refinement.DeterministicPools.Proofs
