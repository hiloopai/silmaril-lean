module

public import Silmaril.SSA.Refinement.NoFault.Rigidity.Defs

/-!
# Nonblocking runs and the two rigid bounds

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.5(ii), 4.11, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NoFault.Proofs

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable {v : Finset A × Cfg A S W F X × E.Q}
variable {L : Set (Tree (thrSigF A F S).R X)}

omit [∀ k, Nominal A (S.Arg k)] in
theorem avoids {ps : Set (Test A S W F X)} (sub : ps ⊆ tests)
    (h : On M sem tests L Sp s c c' p) (ha : Avoids M sem ps Sp s c' p) :
    Avoids M sem ps Sp s c p := by
  intro E _ B q t T o hd hk ho hf P hP q' hx
  exact ha E B q t T o hd hk ho (fits_one_iff.mp hf) P hP q'
    ((h.pool E B q t T o hd hk ho hf).extra P (sub hP) q' hx)

-- Halt at any endpoint without having to name it in the environment.
theorem start_halt (hk : Start E D T t p o q) (b : Bool) :
    Start (E.halt (fun _ => True)) D T t p o (q, b) :=
  ⟨hk.env.halt (fun _ _ _ _ => trivial), hk.id, hk.tbl, hk.part, hk.tok,
    fun π hπ => Prod.ext (hk.state π hπ) rfl⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem halt_disabled (hn : ¬ ∃ w, (sys M sem E).step (D, σ, q) w) :
    Disabled (sys M sem (E.halt (fun _ => True))) (D, σ, (q, true)) := by
  rintro _ (hs | ⟨_, hm⟩)
  · obtain ⟨w, hw, _⟩ := (halt_sim (fun _ => True)).step _ _ _ rfl hs
    exact hn ⟨w, hw⟩
  · cases hm with
    | mk _ mv _ _ _ => cases mv.1

-- An observer allowed to halt on any move exposes a pool with no internal step.
omit [∀ k, Nominal A (S.Arg k)] in
theorem enabled (sep : Separates tests) (h : Avoids M sem tests Sp s c p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v)
    (hl : v.2.1.pool.dom ≠ ∅) (nb : ¬ v.2.1.AtBot) : ∃ w, (sys M sem E).step v w := by
  obtain ⟨D', τ, q'⟩ := v
  by_contra hn
  obtain ⟨P, hP, test⟩ := sep.detects τ hl nb
  obtain ⟨b, _, run⟩ := halt_reach (H := fun _ => True) hr trivial
  exact h (E.halt (fun _ => True)) D (q, b) t T o hd (start_halt hk b) ho hf P hP (q', true)
    ⟨D', τ, run, hl, nb, by rwa [eq_true (halt_disabled hn)]⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Before the first step, only the table and the environment can change. -/
theorem copy_move {b : Bool} (hm : (sys M sem E).move (D, Cfg.one T t c p o, q) b v)
    (d : Tree (thrSigF A F S).R X) :
    ∃ T', v.2.1 = Cfg.one T' t c p o ∧ Fits sem v.2.1 (E.part v.2.2) ∧
      (sys M sem E).move (D, Cfg.one T t d p o, q) b (v.1, Cfg.one T' t d p o, v.2.2) := by
  cases hm with
  | mk hf mv action fit fresh =>
    cases action with
    | quiet h =>
      exact ⟨T, rfl, fit, .mk (fitsAt_one_iff.mp hf) mv (.quiet h)
        (fits_one_iff.mp fit) fresh⟩
    | node act dis =>
      exact ⟨_, rfl, fit, .mk (fitsAt_one_iff.mp hf) mv (.node act dis)
        (fits_one_iff.mp fit) fresh⟩
    | cont h _ _ => cases h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem bot_no_step (hs : (sys M sem E).step (D, Cfg.one (S := S) (X := X) T t ⊥ p o, q) v) : False := by
  cases hs with
  | @mk _ _ _ _ a _ _ _ _ st _ =>
    obtain rfl : a = t := Finset.mem_singleton.mp st.mem_pool
    have no := (LocalOutcomes.at_bottom (M := M) (sem := sem) (D := D) (g := E.part q)
      (σ := Cfg.one (S := S) (X := X) T a ⊥ p o) (FMap.val_single_self a (⊥, p)) p.1).2.2
    exact no ⟨_, _, _, st, Finset.disjoint_empty_right _⟩

-- A bottom singleton has only environment moves. Copy these before
-- taking any steps in the other pool, keeping all marks and exact names.
private inductive Pair (E : Pool.Env A W F X) (c : Tree (thrSigF A F S).R X)
    (t : A) (p : Part A W F) (o : Option F) :
    Finset A × Cfg A S W F X × E.Q → Finset A × Cfg A S W F X × E.Q → Prop
  | mk {D : Finset A} {T : Tbl A W F} {q : E.Q} :
    Pair E c t p o (D, Cfg.one (S := S) (X := X) T t ⊥ p o, q) (D, Cfg.one T t c p o, q)

variable {u w : Finset A × Cfg A S W F X × E.Q}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem replay_move {b : Bool} (h : Pair E c t p o u v) (hm : (sys M sem E).move u b w) :
    ∃ w', (sys M sem E).move v b w' ∧ Pair E c t p o w w' := by
  cases h
  obtain ⟨_, _, _⟩ := w
  obtain ⟨_, rfl, _, mv⟩ := copy_move hm c
  exact ⟨_, mv, .mk⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem replay (h : Pair E c t p o u v) (hr : (sys M sem E).Reach u w) :
    ∃ w', (sys M sem E).Reach v w' ∧ Pair E c t p o w w' := by
  refine Sys.reach_of ?_ h hr
  rintro _ _ _ rel (hs | ⟨_, hm⟩)
  · cases rel
    exact (bot_no_step hs).elim
  · obtain ⟨_, mv, rel'⟩ := replay_move rel hm
    exact ⟨_, .move mv, rel'⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem avoids_bot : Avoids M sem tests Sp s ⊥ p := by
  rintro E _ D q t T o _ _ _ _ P _ q' ⟨_, _, hr, _, nb, _⟩
  obtain ⟨_, _, pair⟩ := replay (c := ⊥) .mk hr
  cases pair
  exact nb ⟨t, p, FMap.val_single_self ..⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem below_bot (sep : Separates tests) (h : On M sem tests L Sp s c ⊥ p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) : (sys M sem E).Div v := by
  refine ⟨_, hr, ?_⟩
  rintro ⟨K, τ, q'⟩ run
  by_cases hb : τ.AtBot
  · exact .inl hb
  have live : τ.pool.dom ≠ ∅ := by
    intro he
    obtain ⟨_, _, hr'⟩ := h.shows.ends E D q t T o hd hk ho hf τ q' ⟨he, K, run⟩
    obtain ⟨_, _, pair⟩ := replay (c := c) .mk hr'
    cases pair
    exact Finset.singleton_ne_empty t he
  obtain ⟨_, step⟩ := enabled sep (avoids Set.Subset.rfl h avoids_bot) hd hk ho hf run live hb
  exact .inr ⟨_, step, run.trans (.step step)⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem bot_rigid (sep : Separates tests) (h : On M sem tests L Sp s c ⊥ p) :
    On M sem tests L Sp s ⊥ c p := by
  refine ⟨h.right, h.left, ?_⟩
  intro E _ D q t T o hd hk ho hf
  have init : Pair E c t p o (D, Cfg.one (S := S) (X := X) T t ⊥ p o, q) (D, Cfg.one T t c p o, q) := .mk
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun P hp q' hx => (avoids_bot E D q t T o hd hk ho hf P hp q' hx).elim⟩
  · rintro τ q' ⟨he, _, hr⟩
    obtain ⟨_, _, pair⟩ := replay init hr
    cases pair
    exact (Finset.singleton_ne_empty t he).elim
  · rintro q' ⟨_, _, hr⟩
    obtain ⟨_, run, pair⟩ := replay init hr
    cases pair
    exact ⟨_, _, run⟩
  · rintro q' ⟨_, _, hr, _⟩
    obtain ⟨_, run, pair⟩ := replay init hr
    cases pair
    exact ⟨_, _, run, below_bot sep h hd hk ho (fits_one_iff.mp hf) run⟩
  · intro hi
    refine Sys.inf_of (fun _ _ _ rel hr => replay rel hr) ?_ init hi
    intro _ v _ rel hm
    obtain ⟨w', mv, rel'⟩ := replay_move rel hm
    exact ⟨v, w', .refl _, mv, rel'⟩

end SSA.Refinement.NoFault.Proofs
