module

public import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Rename

/-!
# Run the deterministic unit to completion before any observer moves

Independent proof of the schedule argument for **Neel Krishnaswami**,
`notes/concurrent/refinement.md` §4.5(ii). Relate each reached upper
state to an already completed lower pool via a prospective upper end.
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

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {u v w u' v' : State S E}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem fits_reach (run : (sys M sem E).Reach u v) (hf : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem v.2.1 (E.part v.2.2) := by
  induction run with
  | refl => exact hf
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk _ step _ => exact step.fits ih
    · cases mv with
      | mk _ _ _ fit _ => exact fit

/-- The upper start and its autonomous progress assumptions. -/
structure Source (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (D : Finset A)
    (T : Tbl A W F) (t : A) (b : Tree S.R X) (p : Part A W F) (o : Option F) (q : E.Q) : Prop where
  start : Start E D T t p o q
  supports : Supports (↑D : Set A) b
  det : M.OneOut b p.1
  fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q)
  finish : ∀ u, (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) u →
    ∃ w, (sys M sem E).SReach u w ∧ w.2.1.pool.dom = ∅

variable (src : Source M sem E D T t b p o q)

/-- The right state has finished. Its data agree with those of a
possible autonomous completion on the left up to a start-fixing permutation. -/
@[expose] def Replay (_ : Source M sem E D T t b p o q) (u v : State S E) : Prop :=
  (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) u ∧
    ∃ w, (sys M sem E).SReach u w ∧ w.2.1.pool.dom = ∅ ∧ Renamed D w.2 v.2

include hW hM hI hsem src in
theorem presentation {U : Tbl A W F} {d : Tree S.R X} {h : W}
    (pre : (segSys M sem E t).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) u)
    (live : u.2.1 = Cfg.one U t (Tree.thrF d) (h, p.2) o)
    (tail : (sys M sem E).SReach u w) (empty : w.2.1.pool.dom = ∅) :
    ∃ y B G, w.2 = (box S U t p o y, u.2.2) ∧ Output M b p.1 D U E u.2.2 B G y := by
  obtain ⟨x, h', _, eq, run⟩ := finish_shape tail empty live
  obtain ⟨B, G, out⟩ := output hW hM hI hsem src.start src.supports src.fit src.det.1 (pre.trans run)
  exact ⟨(x, h'), B, G, eq, out⟩

include hW hM hI hsem in
theorem replay_step (rel : Replay src u v) (st : (sys M sem E).step u u') : Replay src u' v := by
  obtain ⟨pre, w, tail, empty, same⟩ := rel
  have next := pre.trans (.step st)
  obtain ⟨w', tail', empty'⟩ := src.finish _ next
  refine ⟨next, w', tail', empty', ?_⟩
  rcases shape pre with he | ⟨seg, U, d, h, live⟩
  · exact (empty_step he st).elim
  obtain ⟨_, _, _, eq, out⟩ := presentation hW hM hI hsem src seg live tail empty
  obtain ⟨_, _, _, eq', out'⟩ := presentation hW hM hI hsem src seg live (tail'.head st) empty'
  obtain ⟨_, _, _, fix, fix', left, right, _⟩ :=
    Output.align src.det out out' (Finset.disjoint_empty_left D)
  rw [eq] at same
  rw [eq']
  exact ((out'.renamed src.start fix' right).trans (out.renamed src.start fix left).symm).trans same

include hW hM hE hI hsem in
theorem replay_move {m : Bool} (rel : Replay src u v) (mv : (sys M sem E).move u m u') :
    ∃ m' v', (sys M sem E).move v m' v' ∧ (m = true → m' = true) ∧ Replay src u' v' := by
  obtain ⟨pre, w, tail, empty, same⟩ := rel
  have known := Known.reach hW pre (src.start.known (Tree.thrF_supports src.supports))
  have sub := reach_names pre
  have next := pre.trans (.move mv)
  rcases shape pre with he | ⟨seg, U, d, h, live⟩
  · rw [← empty_finish he tail] at same
    obtain ⟨_, _, act, mark, eq⟩ := Renamed.move hW hE hsem src.start.env sub known same mv
    exact ⟨_, _, act, mark, next, u', .refl, (congrArg FMap.dom (move_pool mv)).trans he, eq⟩
  obtain ⟨w', tail', empty'⟩ := src.finish _ next
  have preFit := fits_reach (pre.trans tail.reach) src.fit
  have postFit := fits_reach (next.trans tail'.reach) src.fit
  obtain ⟨_, _, _, eq, out⟩ := presentation hW hM hI hsem src seg live tail empty
  have seg' := seg.trans (.move mv)
  cases mv with
  | @mk K σ σ' r r' B N l g _ offer act _ fresh =>
    change σ = _ at live
    subst σ
    obtain ⟨U', rfl, copy⟩ := move_out act
    obtain ⟨_, _, _, eq', out'⟩ := presentation hW hM hI hsem src seg' rfl tail' empty'
    have apart : Disjoint B K := fresh.mono_right Finset.subset_union_left
    obtain ⟨_, _, z, fix, fix', left, right, avoid⟩ :=
      Output.align src.det out out' (apart.mono_right sub)
    have before := out.renamed src.start fix left
    have after := out'.renamed src.start fix' right
    rw [eq] at preFit same
    rw [eq'] at postFit
    obtain ⟨_, hf⟩ := Renamed.fits hsem src.start.env before preFit
    have fit' := Renamed.fits hsem src.start.env after postFit
    have k := box_known src.start sub known.start.tbl known.state z (S := S)
    have dis := Finset.disjoint_union_right.mpr ⟨apart, avoid⟩
    have step : (sys M sem E).move (K ∪ supp z, box S U t p o z, r) m
        (_, box S U' t p o z, r') :=
      .mk hf offer (copy z.1 (z.2, p.2)) fit'
        (Finset.disjoint_union_right.mpr ⟨dis, dis.mono_right (k.supp_whole hf)⟩)
    obtain ⟨_, _, moved, mark, post⟩ := Renamed.move hW hE hsem src.start.env
      (sub.trans Finset.subset_union_left) k (before.symm.trans same) step
    refine ⟨_, _, moved, mark, next, w', tail', empty', ?_⟩
    rw [eq']
    exact after.trans post

end SSA.Refinement.DeterministicPools.Proofs
