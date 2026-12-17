module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Scene

/-! Tracking the public footprint through observer moves.
Independent proof for Neel Krishnaswami's SC pools. -/

public section
namespace SSA.LoopConversion.HeapCoverage.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}
  {D U : Finset A} {q : E.Q}

open PoolTraces.History
variable {s : Scene A F} {e : Event E} {l : MvLbl A (Heap A) F X}
  {σ τ : Cfg A S (Heap A) F X} {B N : Finset A} {m : Bool} {q' : E.Q}

private theorem visible (kn : Known E U σ q) (ev : E.move q B N l m q')
    (mv : Move sem σ (E.part q) l τ (E.part q')) : Known E (U ∪ B ∪ l.given) τ q' := by
  have sub : U ⊆ U ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨qk, lk⟩ := kn.env.made _ _ _ _ _ _ _ subset_rfl kn.state ev
  exact ⟨kn.env.mono sub, mv.supports (kn.pool.mono sub) (MvLbl.supports_iff.mp lk), qk⟩

private theorem consume (kn : Known E U (hole S X T t o k) q) (ev : E.move q B N l m q') :
    Known E (U ∪ B ∪ l.given) (blank S X T) q' := by
  have sub : U ⊆ U ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨kn.env.mono sub, ?_, (kn.env.made _ _ _ _ _ _ _ subset_rfl kn.state ev).1⟩
  intro π fix
  have ht : π • T = T := (Cfg.supports_tbl kn.pool).mono sub π fix
  simp [blank, Cfg.smul_mk, ht, NomSepAlg.smul_emp]

/-- Information needed from the last event when the finite allowance is stable. -/
structure Pass (S : ActSig) (sem : F → Set (Part A (Heap A) F)) (t : A) (o : Option F)
    (k : Tok A F) (s : Scene A F) (e : Event E) : Prop where
  fresh : Disjoint e.made s.seen
  mv : Move sem (s.sketch X S t o k) (E.part e.src) e.label
    ((s.next S sem t o k e).sketch X S t o k) (E.part e.dst)
  fit : Fits sem ((s.next S sem t o k e).sketch X S t o k) (E.part e.dst)

theorem View.move (M : Machine A S (Heap A)) {z : Part A (Heap A) F} (a : View t o k sem s E (D, σ, q))
    (f : FitsAt sem σ (E.part q) z) (ev : E.move q B N l m q')
    (act : Move sem σ (E.part q) l τ (E.part q')) (fit : Fits sem τ (E.part q'))
    (fresh : Disjoint B (D ∪ supp z.1)) :
    let e : Event E := ⟨q, B, l, m, q'⟩
    let v := s.next S sem t o k e
    View t o k sem v E (D ∪ N ∪ supp z.1, τ, q') ∧ (s.cost ≤ v.cost → Pass S sem t o k s e) := by
  let e : Event E := ⟨q, B, l, m, q'⟩
  let v := s.next S sem t o k e
  have st : (sys M sem E).move (D, σ, q) m
      (D ∪ N ∪ supp z.1, τ, q') := .mk f ev act fit fresh
  have kn := Known.move a.kn st
  have sub : v.seen ⊆ D ∪ N ∪ supp z.1 :=
    (Finset.union_subset (Finset.union_subset_union a.sub (a.kn.env.known _ _ _ _ _ _ ev))
      ((act.given_subset a.kn.pool).trans Finset.subset_union_left)).trans Finset.subset_union_left
  have fr : Disjoint B s.seen := fresh.mono_right (a.sub.trans Finset.subset_union_left)
  have sk := a.sketch
  have shape := a.shape
  dsimp only at shape sk
  change View t o k sem v E _ ∧ (s.cost ≤ v.cost → Pass S sem t o k s e)
  cases taken : s.taken with
  | true =>
    simp only [taken, ↓reduceIte] at shape
    subst σ
    obtain ⟨_, eq⟩ := move_blank act
    have done : v.taken = true := by simp [v, Scene.next, taken]
    change τ = blank S X v.tbl at eq
    have cur : s.sketch X S t o k = blank S X s.tbl := by simp [Scene.sketch, taken]
    have dst : v.sketch X S t o k = τ := by simp [Scene.sketch, done, eq]
    rw [cur] at sk
    have reach := visible sk ev act
    refine ⟨⟨kn, fit, sub, dst.symm ▸ reach, by simp [done, eq]⟩, fun _ => ⟨fr, ?_, ?_⟩⟩
    · exact cur.symm ▸ dst.symm ▸ act
    · exact dst.symm ▸ fit
  | false =>
    simp only [taken, Bool.false_eq_true, ↓reduceIte] at shape
    obtain ⟨c, h, rfl, bound⟩ := shape
    have cur : s.sketch X S t o k = hole S X s.tbl t o k := by simp [Scene.sketch, taken]
    rw [cur] at sk
    have step := move_waiting act
    change (if collects l then τ = blank S X v.tbl else
      τ = waiting v.tbl t o k c h ∧ Move sem _ _ l (hole S X v.tbl t o k) _) at step
    have flag : v.taken = collects l := by simp [v, e, Scene.next, taken]
    cases cl : collects l with
    | true =>
      have tab : v.tbl = s.tbl := by cases l <;> simp_all [collects, v, e, Scene.next, tableStep]
      simp only [cl, ↓reduceIte] at step
      have eq : v.sketch X S t o k = blank S X s.tbl := by simp [Scene.sketch, flag, cl, tab]
      refine ⟨⟨kn, fit, sub, eq.symm ▸ consume sk ev, by simp [flag, cl, step]⟩, ?_⟩
      simp [Scene.cost, flag, cl, taken]
    | false =>
      simp only [cl, Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨eq, mv⟩ := step
      have dst : v.sketch X S t o k = hole S X v.tbl t o k := by simp [Scene.sketch, flag, cl]
      obtain ⟨z', ff, dj⟩ := fits_waiting.mp (eq ▸ fit)
      have ok : h.dom ∩ v.seen ⊆ v.room := by
        intro i hi
        obtain ⟨ih, seen⟩ := Finset.mem_inter.mp hi
        have pub : i ∈ s.seen := by
          rcases Finset.mem_union.mp seen with hit | hit
          · rcases Finset.mem_union.mp hit with old | new
            · exact old
            · exact (Finset.disjoint_left.mp fresh new (Finset.mem_union_left _ (waiting_known a.kn ih))).elim
          · exact mv.given_subset sk.pool hit
        refine Finset.mem_sdiff.mpr ⟨bound (Finset.mem_inter.mpr ⟨ih, pub⟩), ?_⟩
        change i ∉ Scene.used S sem t o k v.tbl (E.part q')
        rw [Scene.used_eq _ _ _ _ _ ff]
        exact Finset.disjoint_left.mp dj ih
      refine ⟨⟨kn, fit, sub, dst.symm ▸ visible sk ev mv, ?_⟩, fun _ => ⟨fr, ?_, ?_⟩⟩
      · simp only [flag, cl, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c, h, eq, ok⟩
      · exact cur.symm ▸ dst.symm ▸ mv
      · exact ⟨z', dst.symm ▸ ff⟩

/-- The last event still controls the public footprint after any
number of silent steps by the base thread. -/
theorem record (hl : ∀ a, M.LocalAct a)
    {w : List (Event E)} {u v : Finset A × Cfg A S (Heap A) F X × E.Q}
    (path : Along M sem E w u v) (start : View t o k sem s E u) :
    let read := s.read S sem t o k
    View t o k sem (read w) E v ∧
      ∀ w' e, w = w' ++ [e] → (read w').cost ≤ (read w).cost → Pass S sem t o k (read w') e := by
  dsimp only
  induction path with
  | refl => exact ⟨start, by simp⟩
  | step _ st ih =>
    obtain ⟨view, last⟩ := ih start
    exact ⟨view.step hl st, last⟩
  | @move w _ _ _ e _ mv ih =>
    rw [Scene.snoc]
    obtain ⟨view, _⟩ := ih start
    cases mv with
    | mk f ev act fit fresh =>
      obtain ⟨next, pass⟩ := View.move M view f ev.1 act fit fresh
      rw [← ev.2] at next pass
      refine ⟨next, fun u b eq hle => ?_⟩
      obtain ⟨rfl, rfl⟩ := List.concat_inj.mp (by simpa only [List.concat_eq_append] using eq)
      exact pass hle

end SSA.LoopConversion.HeapCoverage.Proofs
