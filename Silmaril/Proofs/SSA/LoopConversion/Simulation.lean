module

public import Silmaril.SSA.LoopConversion.Square.Thms

/-!
The current converted entry is fixed before inspecting any further rounds.
Uniqueness is needed only to match in the opposite direction.
-/

public section
universe u
namespace SSA.LoopConversion.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

variable (L : Bridge M sem) (a : Body M s I c) (b : Body M s J d)
  (k : Conversion M s I J m)

include L k in
theorem silent (hi : I x w) :
    Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (m x) (fun _ => (⊥ : Tree S.R Y)))) ⊥ (w, SepAlg.emp) := by
  let bot : Z → Tree S.R Y := fun _ => ⊥
  have st : FunSupports (↑s : Set A) bot := fun π _ _ => Tree.smul_bot π
  have sb : FunSupports (↑s : Set A) (fun _ : X => (⊥ : Tree S.R Y)) :=
    fun π _ _ => Tree.smul_bot π
  have sm := support_bind k.support st
  have hbot : Confined M (⊥ : Tree S.R Y) w := ⟨Acts.bot _, not_faults_bot M⟩
  have hm := prefix_safe L.eqv k hi (f := bot) (fun _ => Acts.bot _) (fun _ _ _ => not_faults_bot M)
  rw [← Tree.thrF_bot]
  refine ⟨(below_iff L sm sb hm hbot).mpr ⟨?_, fun _ => diverges_bot M⟩,
    (below_iff L sb sm hbot hm).mpr ⟨fun _ _ ex => (not_exits_bot M ex).elim, ?_⟩⟩
  · intro y v ex
    obtain ⟨_, _, _, bad⟩ := (bind_exit L.eqv (k.support.apply x) st (k.actions x)
      (fun _ => Acts.bot _)).mp ex
    exact (not_exits_bot M bad).elim
  · intro _
    obtain ⟨_, _, ex⟩ := conversion_exit L k hi
    exact Diverges.bind_right st ex (Finset.disjoint_empty_left _) (diverges_bot M)

include L a b k

private theorem converted_rounds
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (m x) d) (Tree.bind (c x) (hat m))) :
    RoundMatch M (fun j t i u => I i u ∧ M.Exits (m i) u ∅ j t) d c := by
  have hsq i u (hx : I i u) :=
    (below_iff L (support_bind k.support b.support) (support_bind a.support (hat_support k))
      (prefix_safe L.eqv k hx b.actions b.safe) (square_safe L.eqv a k hx)).mp (sq i u hx)
  constructor
  · rintro j t i u y r ⟨hx, hm⟩ done
    have ex := (bind_exit L.eqv (k.support.apply i) b.support (k.actions i) b.actions).mpr
      ⟨j, t, hm, done⟩
    exact (square_done L.eqv a k).mp ((hsq i u hx).1 _ _ ex)
  · rintro j t i u j' t' ⟨hx, hm⟩ more
    have ex := (bind_exit L.eqv (k.support.apply i) b.support (k.actions i) b.actions).mpr
      ⟨j, t, hm, more⟩
    obtain ⟨i', u', old, cv⟩ := (square_more L.eqv a k).mp ((hsq i u hx).1 _ _ ex)
    exact ⟨i', u', old, a.next hx old, cv⟩
  · rintro j t i u ⟨hx, hm⟩ div
    exact (square_div L.eqv a k hx).mp ((hsq i u hx).2
      (div.bind_right b.support hm (Finset.disjoint_empty_left _)))

theorem forward
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (m x) d) (Tree.bind (c x) (hat m)))
    (hi : I x w) :
    Below M sem s x w (Tree.bind (m x) (Tree.dagger d)) (Tree.dagger c x) := by
  let R j t i u := I i u ∧ M.Exits (m i) u ∅ j t
  have rm : RoundMatch M R d c := converted_rounds L a b k sq
  have acts := Acts.dagger b.actions
  have safe := prefix_safe L.eqv k hi acts (fun _ _ hj => (confined_loop L.eqv b hj).2)
  refine (below_iff L (support_bind k.support b.support.dagger) a.support.dagger
    safe (confined_loop L.eqv a hi)).mpr ⟨?_, ?_⟩
  · intro y r ex
    obtain ⟨j, t, cv, ex'⟩ :=
      (bind_exit L.eqv (k.support.apply x) b.support.dagger (k.actions x) acts).mp ex
    exact match_exit L.eqv b a rm (show R j t x w from ⟨hi, cv⟩) ex'
  · intro div
    rcases (bind_div L.eqv (k.support.apply x) b.support.dagger (k.actions x)).mp div with
      bad | ⟨j, t, cv, hd⟩
    · exact (k.ends x w hi bad).elim
    · exact match_div L.eqv b a rm (show R j t x w from ⟨hi, cv⟩) hd

private theorem lift_original
    (rm : RoundMatch M (fun i u j t => I i u ∧ M.Exits (m i) u ∅ j t) c d)
    (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) := by
  have acts := Acts.dagger b.actions
  have safe := prefix_safe L.eqv k hi acts (fun _ _ hj => (confined_loop L.eqv b hj).2)
  obtain ⟨j, t, cv⟩ := conversion_exit L k hi
  have rel : I x w ∧ M.Exits (m x) w ∅ j t := ⟨hi, cv⟩
  refine (below_iff L a.support.dagger (support_bind k.support b.support.dagger)
    (confined_loop L.eqv a hi) safe).mpr ⟨?_, ?_⟩
  · intro y r ex
    exact (bind_exit L.eqv (k.support.apply x) b.support.dagger (k.actions x) acts).mpr
      ⟨j, t, cv, match_exit L.eqv a b rm rel ex⟩
  · intro div
    exact (match_div L.eqv a b rm rel div).bind_right b.support.dagger cv
      (Finset.disjoint_empty_left _)

theorem backward_exit
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (hi : I x w) (ex : M.Exits (Tree.dagger c x) w ∅ y r) :
    M.Exits (Tree.bind (m x) (Tree.dagger d)) w ∅ y r := by
  have hsq i u (hx : I i u) :=
    (below_iff L (support_bind a.support (hat_support k)) (support_bind k.support b.support)
      (square_safe L.eqv a k hx) (prefix_safe L.eqv k hx b.actions b.safe)).mp (sq i u hx)
  obtain ⟨_, _, _, run, eq⟩ := ex.rounds L.eqv a.support (Finset.Subset.refl _)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq.symm).1
  have sd : FunSupports (↑s : Set A) (Sum.elim Tree.ret (Tree.dagger d)) :=
    fun π hp t => by cases t with
      | inl y => exact Tree.smul_ret π y
      | inr z => exact b.support.dagger π hp z
  suffices aux : ∀ e u B y r, M.RExits c (s ∪ supp x) e u B y r →
      ∀ i, e = c i → I i u → M.Exits (Tree.bind (m i) (Tree.dagger d)) u ∅ y r from
    aux _ _ _ _ _ run x rfl hi
  intro e u B t r run
  induction run with
  | done ex _ =>
    rintro i rfl h
    have hdone := (square_done L.eqv a k).mpr (noNames (a.actions i) ex ▸ ex)
    rw [SimHyp.unfold_right]
    simpa using ((hsq i _ h).1 _ _ hdone).bind sd (Finset.disjoint_empty_left _) (.ret _ _)
  | next ex _ _ ih =>
    rintro i rfl h
    have old := noNames (a.actions i) ex ▸ ex
    obtain ⟨j, v, cv, tail⟩ :=
      (bind_exit L.eqv (k.support.apply _) b.support.dagger (k.actions _) (Acts.dagger b.actions)).mp
        (ih _ rfl (a.next h old))
    have more := (square_more L.eqv a k).mpr ⟨_, _, old, cv⟩
    rw [SimHyp.unfold_right]
    simpa using ((hsq i _ h).1 _ _ more).bind sd (Finset.disjoint_empty_left _) tail

theorem backward_iff_div
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) ↔
      (M.Diverges (Tree.dagger c x) w → ∃ j t, M.Exits (m x) w ∅ j t ∧ M.Diverges (Tree.dagger d j) t) := by
  have safe := prefix_safe L.eqv k hi (Acts.dagger b.actions) (fun _ _ hj => (confined_loop L.eqv b hj).2)
  rw [below_iff L a.support.dagger (support_bind k.support b.support.dagger) (confined_loop L.eqv a hi) safe,
    bind_div L.eqv (k.support.apply x) b.support.dagger (k.actions x), or_iff_right (k.ends x w hi)]
  exact and_iff_right (fun _ _ ex => backward_exit L a b k sq hi ex)

theorem backward
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (one : ∀ x w, I x w → M.OneOut (m x) w) (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) := by
  have hsq i u (hx : I i u) :=
    (below_iff L (support_bind a.support (hat_support k)) (support_bind k.support b.support)
      (square_safe L.eqv a k hx) (prefix_safe L.eqv k hx b.actions b.safe)).mp (sq i u hx)
  let R i u j t := I i u ∧ M.Exits (m i) u ∅ j t
  have rm : RoundMatch M R c d := by
    constructor
    · rintro i u j t y r ⟨hx, hm⟩ done
      have ex := (hsq i u hx).1 _ _ ((square_done L.eqv a k).mpr done)
      obtain ⟨_, _, cv, nx⟩ :=
        (bind_exit L.eqv (k.support.apply i) b.support (k.actions i) b.actions).mp ex
      obtain ⟨rfl, rfl⟩ := unique_exit (one i u hx) cv hm
      exact nx
    · rintro i u j t i' u' ⟨hx, hm⟩ more
      have hi' := a.next hx more
      obtain ⟨j', t', cv'⟩ := conversion_exit L k hi'
      have ex := (hsq i u hx).1 _ _ ((square_more L.eqv a k).mpr ⟨i', u', more, cv'⟩)
      obtain ⟨_, _, cv, nx⟩ :=
        (bind_exit L.eqv (k.support.apply i) b.support (k.actions i) b.actions).mp ex
      obtain ⟨rfl, rfl⟩ := unique_exit (one i u hx) cv hm
      exact ⟨j', t', nx, hi', cv'⟩
    · rintro i u j t ⟨hx, hm⟩ div
      have ex := (hsq i u hx).2 ((square_div L.eqv a k hx).mpr div)
      rcases (bind_div L.eqv (k.support.apply i) b.support (k.actions i)).mp ex with
        bad | ⟨_, _, cv, hd⟩
      · exact (k.ends i u hx bad).elim
      · obtain ⟨rfl, rfl⟩ := unique_exit (one i u hx) cv hm
        exact hd
  exact lift_original L a b k rm hi

/-- At each fixed converted entry progress produces a round outcome.
Its forward match exhausts the outcomes of the deterministic original round. -/
theorem deterministic
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (m x) d) (Tree.bind (c x) (hat m)))
    (one : ∀ x w, I x w → M.OneOut (c x) w) (hi : I x w) :
    Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.dagger c x)) (Tree.thrF (Tree.bind (m x) (Tree.dagger d))) (w, emp) := by
  have rm := converted_rounds L a b k sq
  let R i u j t := I i u ∧ M.Exits (m i) u ∅ j t
  have progress {i u j t} (r : R i u j t) :
      M.Diverges (d j) t ∨ ∃ z v, M.Exits (d j) t ∅ z v := by
    by_cases hd : M.Diverges (d j) t
    · exact .inl hd
    obtain ⟨_, z, v, ex⟩ := exists_exit L.noInvent (b.support.apply j)
      (b.safe j t (k.post r.1 r.2)) (fun ⟨_, _, g, _, _, _, bad⟩ => L.i0 g _ bad) hd
    exact .inr ⟨z, v, noNames (b.actions j) ex ▸ ex⟩
  have excl {i u z v} (h : I i u) (div : M.Diverges (c i) u)
      (ex : M.Exits (c i) u ∅ z v) : False := by
    rcases (one i u h).2 with ⟨_, hn⟩ | ⟨_, _, hn, _⟩
    · exact hn _ ⟨∅, z, v, ex, rfl⟩
    · exact hn div
  refine ⟨lift_original L a b k ?_ hi, forward L a b k sq hi⟩
  constructor
  · intro i u j t y v r ex
    rcases progress r with div | ⟨z | z, v', nx⟩
    · exact (excl r.1 (rm.div r div) ex).elim
    · obtain ⟨eq, rfl⟩ := unique_exit (one i u r.1) ex (rm.done r nx)
      cases eq
      exact nx
    · obtain ⟨_, _, more, _⟩ := rm.more r nx
      cases (unique_exit (one i u r.1) ex more).1
  · intro i u j t i' u' r ex
    rcases progress r with div | ⟨z | z, v', nx⟩
    · exact (excl r.1 (rm.div r div) ex).elim
    · cases (unique_exit (one i u r.1) ex (rm.done r nx)).1
    · obtain ⟨_, _, more, rel⟩ := rm.more r nx
      obtain ⟨eq, rfl⟩ := unique_exit (one i u r.1) ex more
      cases eq
      exact ⟨z, v', nx, rel⟩
  · intro i u j t r div
    rcases progress r with hd | ⟨z | z, v', nx⟩
    · exact hd
    · exact (excl r.1 div (rm.done r nx)).elim
    · obtain ⟨_, _, more, _⟩ := rm.more r nx
      exact (excl r.1 div more).elim

end SSA.LoopConversion.Proofs
