module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms

/-!
# Replaying environment moves after replacing a private credential

The move rules are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.MovePaint
open Pool SepAlg
open scoped ProdAlg

variable {T T' : Tbl ℤ World Formula} {l : Lbl ℤ World Formula}
  {g g' p r : PartR} {y : ℤ} {c : Credit}

private theorem split_none (hj : Join p r g) (hg : g.2.2.1.val y = none) :
    p.2.2.1.val y = none ∧ r.2.2.1.val y = none :=
  (OJoin.eq_none_iff (FMap.join_iff.mp hj.2.2.1 y)).mp hg

private theorem cell_ne {a : ℤ} {d : LCell Formula} (hj : Join p (cell World a d) g)
    (hg : g.2.2.1.val y = none) : a ≠ y := by
  rintro rfl
  obtain ⟨_, he, _⟩ := cell_sub (Sub.of_join_right hj)
  rw [hg] at he
  cases he

private theorem lock_free {a : ℤ} {f : Formula} (hn : a ≠ y) (hr : r.2.2.1.val y = none) :
    paintLock y c a (f, .free r) = (f, .free r) := by
  simp only [paintLock, paintFormula, ite_eq_right hn, paintLockState, paint_eq_of_none hr]

private theorem lock_held {a : ℤ} {f : Formula} (hn : a ≠ y) :
    paintLock y c a (f, .held) = (f, .held) := by
  simp only [paintLock, paintFormula, ite_eq_right hn, paintLockState]

/-- A part deposited in the table comes from the input. One withdrawn from
the table occurs in the output. Neither can therefore contain a share of y. -/
private theorem tact (hg : g.2.2.1.val y = none) (hg' : g'.2.2.1.val y = none)
    (ha : TAct sem T g l T' g') :
    TAct sem (tblPaint y c T) g l (tblPaint y c T') g' := by
  cases ha with
  | fork a Q he hj =>
    rw [tblPaint_thIns]
    exact .fork a Q (by rw [tblPaint_th, he]; rfl) hj
  | stop a Q pq he hs hj =>
    have h := paint_eq_of_none (c := c) (split_none hj hg).1
    simp only [tblPaint_thIns, paintThread, paintThreadState, h]
    exact .stop a Q pq (by rw [tblPaint_th, he]; rfl) hs hj
  | join a Q pq hj he hk =>
    have h := paint_eq_of_none (c := c) (split_none hk hg').2
    rw [tblPaint_thDel]
    refine .join a Q pq hj ?_ hk
    simp only [tblPaint_th, he, Option.map_some, paintThread, paintThreadState, h]
  | detach a Q e hj hs he hr =>
    rw [tblPaint_thDel]
    refine .detach a Q (paintThreadState y c e) hj hs (by rw [tblPaint_th, he]; rfl) ?_
    cases e with
    | running => rfl
    | stopped r =>
      change r = emp at hr
      change paint y c r = emp
      rw [hr, paint_emp]
  | newlock a R r hp he hs hj hk =>
    rw [tblPaint_lkIns, lock_free (cell_ne hk hg') (split_none hj hg).1]
    exact .newlock a R r hp (by rw [tblPaint_lk, he]; rfl) hs hj hk
  | acquire a d r hd hj he hk ht =>
    have hn := cell_ne hj hg
    rw [tblPaint_lkIns, lock_held hn]
    refine .acquire a d r hd hj ?_ hk ht
    rw [tblPaint_lk, he, Option.map_some, lock_free hn (split_none ht hg').2]
  | release a d r hd hj he hs hk ht =>
    have hn := cell_ne hj hg
    have hr := (split_none hk (split_none hj hg).1).1
    rw [tblPaint_lkIns, lock_free hn hr]
    refine .release a d r hd hj ?_ hs hk ht
    rw [tblPaint_lk, he, Option.map_some, lock_held hn]
  | destroy a R r hj he hk =>
    rw [tblPaint_lkDel]
    refine .destroy a R r hj ?_ hk
    rw [tblPaint_lk, he, Option.map_some, lock_free (cell_ne hj hg) (split_none hk hg').2]

private theorem eact (hg : g.2.2.1.val y = none) (hg' : g'.2.2.1.val y = none)
    (ha : EAct sem T g l T' g') :
    EAct sem (tblPaint y c T) g l (tblPaint y c T') g' := by
  cases ha with
  | fork a Q h hj => exact .fork a Q (tact hg (split_none hj hg').1 h) hj
  | stop a Q pq hj he h =>
    exact .stop a Q pq hj (by rw [tblPaint_th, he]; rfl) (tact (split_none hj hg).1 hg' h)
  | gone a Q pq hj he hs => exact .gone a Q pq hj (by rw [tblPaint_th, he]; rfl) hs
  | node hl h => exact .node hl (tact hg hg' h)

private theorem eact_good (ha : EAct sem T g l T' g') (hT : T.Good sem) : T'.Good sem := by
  cases ha with
  | gone => exact hT
  | fork _ _ h | stop _ _ _ _ _ h | node _ h => exact h.good hT

variable {X : Type} {σ τ σ' : Config X}

theorem move {m : MvLbl ℤ World Formula X} (hp : Painted y c σ τ)
    (hg : g.2.2.1.val y = none) (hg' : g'.2.2.1.val y = none) (hm : Move sem σ g m σ' g')
    (ht : τ.toTbl.Good sem) (hf : Fits sem σ' g') :
    ∃ τ', Move sem τ g m τ' g' ∧ Painted y c σ' τ' ∧ τ'.pool = τ.pool ∧ Fits sem τ' g' := by
  have fit {τ'} (h : Painted y c σ' τ') (hT : τ'.toTbl.Good sem) : Fits sem τ' g' :=
    h.fits (paint_eq_of_none hg') hf hT
  cases hm with
  | quiet h => exact ⟨τ, .quiet h, hp, rfl, fit hp ht⟩
  | @node _ l T' ha hd =>
    have he : EAct sem τ.toTbl g l (tblPaint y c T') g' := by
      rw [hp.tbl]
      exact eact hg hg' ha
    rw [← hp.pool_dom, ← hp.out_dom] at hd
    exact ⟨_, .node he hd, hp.withTbl T', rfl, fit (hp.withTbl T') (eact_good he ht)⟩
  | @cont _ t x p p' ho hj hk =>
    have he := hp.lookupOut ho
    rw [paint_eq_of_none (split_none hj (split_none hk hg').2).1] at he
    have hj' : Join p (τ.tokPart t) p' := by simpa only [Cfg.tokPart, hp.tok] using hj
    have hp' := (hp.dropOut t).dropTok t
    refine ⟨_, ?_, hp', rfl, fit hp' ht⟩
    rw [← hp.tok]
    exact .cont he hj' hk

theorem emove {Q : Type} {part : Q → PartR}
    {mv : Q → Finset ℤ → Finset ℤ → MvLbl ℤ World Formula X → Q → Prop}
    {D D' : Finset ℤ} {q q' : Q} (hp : Painted y c σ τ)
    (hg : (part q).2.2.1.val y = none) (hg' : (part q').2.2.1.val y = none)
    (hm : EMove sem part mv (D, σ, q) (D', σ', q')) (ht : τ.toTbl.Good sem) :
    ∃ τ', EMove sem part mv (D, τ, q) (D', τ', q') ∧ Painted y c σ' τ' ∧ τ'.pool = τ.pool := by
  cases hm with
  | mk hf hv hm hf' hd =>
    obtain ⟨τ', hm', hp', he, ht'⟩ := move hp hg hg' hm ht hf'
    have h := EMove.mk (D := D) (hp.fitsAt (paint_eq_of_none hg) hf ht) hv hm' ht' hd
    exact ⟨τ', h, hp', he⟩

end SSA.LocalDivergence.Relay.Proofs.MovePaint
