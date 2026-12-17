module

public import Silmaril.Proofs.SSA.LoopConversion.HeapCoverage.Replay

/-! From exact finite histories to one infinitely marked run.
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

variable {b : Tree S.R X} {p : Part A (Heap A) F}

private theorem initial (kn : Known E D (Cfg.one T t b.thrF p o) q)
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q)) :
    View t o p.2 sem (Scene.init T D) E (D, Cfg.one T t b.thrF p o, q) := by
  have hs := kn.start
  have sub : supp (𝔸 := A) ((emp : Heap A), p.2) ⊆ D := by
    rw [supp_prod]
    refine Finset.union_subset (supp_subset (fun π _ => NomSepAlg.smul_emp π)) ?_
    have whole : supp (𝔸 := A) p.1 ∪ supp p.2 ⊆ D := by rw [← supp_prod]; exact hs.part
    exact Finset.subset_union_right.trans whole
  have start : Start E D T t (emp, p.2) o q := ⟨hs.env, hs.id, hs.tbl, sub, hs.tok, hs.state⟩
  exact ⟨kn, fit, subset_rfl, start.known (fun π _ => Tree.smul_bot π),
    .inl b, p.1, rfl, Finset.inter_subset_right⟩

omit [∀ j, Nominal A (S.Arg j)] [∀ j, Nominal A (S.Ret j)] [MulAction (FinPerm A) E.Q] in
private theorem init_seen (w : List (Event E)) : D ⊆ ((Scene.init T D).read S sem t o k w).seen := by
  induction w using List.reverseRecOn with
  | nil => exact subset_rfl
  | append_singleton _ _ ih =>
    rw [Scene.snoc]
    exact (ih.trans Finset.subset_union_left).trans Finset.subset_union_left

variable (hl : ∀ a, M.LocalAct a)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hl hs in
theorem inf_of_words {a : Finset A × Cfg A S (Heap A) F X × E.Q}
    (kn : Known E D (Cfg.one T t b.thrF p o) q)
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    (words : ∀ w u, Along M sem E w a u → ∃ K τ,
      Along M sem E w (D, Cfg.one T t b.thrF p o, q) (K, τ, u.2.2))
    (infinite : (sys M sem E).Inf a) : Infs M sem E D (Cfg.one T t b.thrF p o) q := by
  classical
  let H := sys M sem E
  let read : List (Event E) → Scene A F := (Scene.init T D).read S sem t o p.2
  have init := initial kn fit
  -- Minimize only over prefixes with an actual infinite marked extension.
  have ex : ∃ n, ∃ w u, Along M sem E w a u ∧ H.Inf u ∧ (read w).cost = n :=
    ⟨_, [], a, .refl _, infinite, rfl⟩
  let n := Nat.find ex
  let R := fun (u v : Finset A × Cfg A S (Heap A) F X × E.Q) =>
    ∃ w, Along M sem E w a u ∧ (read w).cost = n ∧ Parked S sem D t o p.2 (read w) u.2.2 v
  have move : ∀ u v u' m, R u v → H.move u m u' → H.Inf u' → ∃ v', H.move v m v' ∧ R u' v' := by
    rintro _ v _ m ⟨w, path, cost, park⟩ mv more
    cases mv with
    | @mk _ _ _ r r' B N l _ f ev act f' fresh =>
      let e : Event E := ⟨r, B, l, m, r'⟩
      have pre := path.move e (.mk f ⟨ev, rfl⟩ act f' fresh)
      obtain ⟨_, _, run⟩ := words _ _ pre
      obtain ⟨view, last⟩ := record hl run init
      have min : (read w).cost ≤ (read (w ++ [e])).cost := by
        rw [cost]
        exact Nat.find_min' ex ⟨_, _, pre, more, rfl⟩
      have pass := last w e rfl min
      have eq : read (w ++ [e]) = (read w).next S sem t o p.2 e := Scene.snoc ..
      change View _ _ _ _ (read (w ++ [e])) _ _ at view
      rw [eq] at min view
      obtain ⟨v', tr, parked⟩ := Parked.move (M := M) hs kn.env (e := e) ev min pass view.sketch park
      exact ⟨v', tr, _, pre, by rw [eq, (Scene.stable min).1, cost], eq.symm ▸ parked⟩
  have lift : ∀ u v u', R u v → H.Reach u u' → H.Inf u' → ∃ v', H.Reach v v' ∧ R u' v' := by
    intro u v u' pair path
    induction path with
    | refl => exact fun _ => ⟨_, .refl _, pair⟩
    | tail _ tr ih =>
      intro more
      obtain ⟨v', path', rel⟩ := ih (Sys.Inf.of_reach (.single tr) more)
      rcases tr with st | ⟨m, mv⟩
      · obtain ⟨w, pre, cost, park⟩ := rel
        cases st
        exact ⟨v', path', w, pre.step (.mk (by assumption) (by assumption) (by assumption)), cost, park⟩
      · obtain ⟨_, mv', r'⟩ := move _ _ _ _ rel mv more
        exact ⟨_, path'.trans (.move mv'), r'⟩
  obtain ⟨w, u, pre, more, cost⟩ := Nat.find_spec ex
  obtain ⟨K, τ, run⟩ := words _ _ pre
  have parked := (record hl run init).1.park (init_seen w)
  apply Sys.Inf.of_reach (reach_iff.mpr ⟨_, run⟩)
  refine ⟨fun v => ∃ u, H.Inf u ∧ R u v, ⟨u, more, w, pre, cost, parked⟩, ?_⟩
  rintro v ⟨u, inf, rel⟩
  obtain ⟨_, _, path, mv, rest⟩ := inf.unfold
  obtain ⟨_, path', mid⟩ := lift _ _ _ rel path (rest.of_move mv)
  obtain ⟨_, mv', rel'⟩ := move _ _ _ _ mid mv rest
  exact ⟨_, _, path', mv', _, rest, rel'⟩

end SSA.LoopConversion.HeapCoverage.Proofs
