module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
public import Silmaril.SSA.Refinement.DeterministicPools.Thms

/-! Independent proof for Neel Krishnaswami's SC order on runs.
A cutoff with no reachable bottom simulates the unbounded loop step for step. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)] in
private theorem roots {σ τ : Cfg A S W F Y} (h : PRel (BotCut c) Eq σ τ)
    (hn : ¬ σ.AtBot) {i : A} {u v : Tree (thrSigF A F S).R Y} {r : Part A W F}
    (hu : σ.pool.val i = some (u, r)) (hv : τ.pool.val i = some (v, r)) :
    Head (BotCut c) Eq u v := by
  obtain ⟨v', hv', rel⟩ := h.thr hu
  obtain rfl := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).1
  exact head_botCut rel (fun e => hn ⟨i, r, e ▸ hu⟩)

theorem below_cut_of_no_bot (n : ℕ)
    (nb : ∀ {v}, (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o, q) v →
      ¬ v.2.1.AtBot) :
    PoolLeR M sem E D (Cfg.one T t (Tree.dagger c x) p o)
      (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q := by
  let U := sys M sem E
  let cut := (D, Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o, q)
  let full := (D, Cfg.one T t (Tree.dagger c x) p o, q)
  let R := fun (a b : Finset A × Cfg A S W F Y × E.Q) =>
    a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ PRel (BotCut c) Eq b.2.1 a.2.1 ∧ U.Reach cut b
  have init : R full cut := ⟨rfl, rfl,
    ⟨rfl, rfl, MRel.single t ⟨⟨Tree.ret (Sum.inr x), n,
      (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) n))).symm,
      (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm⟩, rfl⟩,
      MRel.empty, rfl⟩, .refl _⟩
  have sim : U.Sim U R := by
    constructor
    · rintro _ ⟨K, σ, r⟩ _ ⟨ek, er, h, pre⟩ ⟨fit, step, fresh⟩
      dsimp only at ek er
      subst K r
      obtain ⟨τ, st, rel⟩ := step.rel h.flip (fun _ _ _ hv hu _ => (roots h (nb pre) hu hv).flip)
      have s := EStep.mk (part := E.part) (h.flip.fitsAt fit) st fresh
      exact ⟨_, s, rfl, rfl, rel.flip, pre.trans (.step s)⟩
    · rintro _ ⟨K, σ, r⟩ mark _ ⟨ek, er, h, pre⟩ ⟨fit, mv, act, fit', fresh⟩
      dsimp only at ek er
      subst K r
      obtain ⟨l, τ, act', rel, eq⟩ := act.rel h.flip
      obtain rfl := lrel_eq eq.flip
      have m := EMove.mk (part := E.part) (mv := fun a B N l b => E.move a B N l mark b)
        (h.flip.fitsAt fit) mv act' (rel.fits_iff.mpr fit') fresh
      exact ⟨mark, _, m, id, rfl, rfl, rel.flip, pre.trans (.move m)⟩
    · rintro a b ⟨_, _, h, pre⟩ ⟨i, r, hit⟩
      obtain ⟨u, hu, _⟩ := h.thr' hit
      have hd := roots h (nb pre) hu hit
      generalize he : (⊥ : Tree (thrSigF A F S).R Y) = v at hd
      cases hd with
      | ret _ => exact (Tree.bot_ne_ret _ he).elim
      | node _ => exact (Tree.bot_ne_node _ _ he).elim
  refine ⟨⟨?_, ?_, ?_, sim.inf init⟩, ?_⟩
  · rintro σ r ⟨empty, K, reach⟩
    obtain ⟨⟨_, τ, _⟩, hr, rfl, rfl, h, _⟩ := sim.reach init reach
    obtain rfl := h.eq_of_empty_eq (h.pool.dom_eq ▸ empty)
    exact ⟨empty, _, hr⟩
  · rintro r ⟨K, σ, reach⟩
    obtain ⟨⟨_, τ, _⟩, hr, rfl, rfl, _⟩ := sim.reach init reach
    exact ⟨_, τ, hr⟩
  · rintro r ⟨K, σ, reach, dv⟩
    obtain ⟨⟨_, τ, _⟩, hr, rel⟩ := sim.reach init reach
    have dv' := sim.div rel dv
    obtain ⟨rfl, rfl, _⟩ := rel
    exact ⟨_, τ, hr, dv'⟩
  · rintro r ⟨K, σ, reach, live, dead⟩
    obtain ⟨⟨_, τ, _⟩, hr, rfl, rfl, h, _⟩ := sim.reach init reach
    exact ⟨_, τ, hr, h.pool.dom_eq ▸ live, dead_rel h (fun _ _ _ _ => roots h (nb hr)) dead⟩

theorem below_cut (n : ℕ)
    (hn : ∀ r, ¬ DivAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q r) :
    PoolLeR M sem E D (Cfg.one T t (Tree.dagger c x) p o)
      (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q := by
  apply below_cut_of_no_bot n
  rintro ⟨K, σ, r⟩ pre bad
  exact hn r ⟨K, σ, pre, ⟨(sys M sem E).bot, bad, fun _ h => .inl h⟩⟩

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] {b : Tree S.R Y}

theorem below_of_exit (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    {n : ℕ} (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (bound : LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n x) b.thrF p)
    (one : M.OneOut b p.1) {B : Finset A} {y : Y} {w : W} (exit : M.Exits b p.1 B y w) :
    LeRet M sem D (Tree.dagger c x) b.thrF p := by
  have pools : ∀ (E : Pool.Env A W F Y) [MulAction (FinPerm A) E.Q] K q t T o, D ⊆ K →
      Start E K T t p o q → StopOk sem (fun _ => ∅) o →
      Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q) →
      PoolLeR M sem E K (Cfg.one T t (Tree.dagger c x) p o) (Cfg.one T t b.thrF p o) q := by
    intro E _ K q t T o sub st ok fit
    have upper := bound.poolLeR_one E sub st ok (fits_one_iff.mp fit)
    have known := st.known (bound.valid'.sup.mono sub)
    exact (below_cut n (fun r dv => (one.of_exit exit).1
      (Refinement.DeterministicPools.diverges_alone hw hp known one.1 (upper.le.divAt r dv)))).trans upper
  exact ⟨valid, bound.valid',
    showsLeS_iff.mpr fun E _ K q t T o sub st ok fit => (pools E K q t T o sub st ok fit).le,
    fun E _ K q t T o sub st ok fit => (pools E K q t T o sub st ok fit).stuck⟩

end SSA.RunEffects.DetLoop.Proofs
