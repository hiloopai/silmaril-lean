module

public import Silmaril.SSA.Refinement.Observations.Defs
public import Silmaril.Proofs.SSA.Refinement.Observations.Return

/-! New proofs for Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md` §4.5(ii).
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Observations.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

variable {v : Finset A × Cfg A S W F X × E.Q}

-- Halt at any endpoint without having to name it in the environment.
private theorem start_halt (hk : Start E D T t p o q) (b : Bool) :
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

theorem progress (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) :
    ¬ (sys M sem E).Div v ∧ (v.2.1.pool.dom ≠ ∅ → ∃ w, (sys M sem E).step v w) := by
  obtain ⟨D', τ, q'⟩ := v
  have nd : ¬ (sys M sem E).Div (D', τ, q') := fun dv =>
    return_no_div (fits_one_iff.mp hf)
      (h.base.shows.divAt E D q t T o hd hk ho hf q' ⟨D', τ, hr, dv⟩)
  refine ⟨nd, fun hl => ?_⟩
  by_contra hn
  have nb : ¬ τ.AtBot := fun hb => nd (.of_bot hb)
  obtain ⟨P, hP, test⟩ := sep.detects τ hl nb
  let K := E.halt (fun _ => True)
  obtain ⟨b, _, run⟩ := halt_reach (H := fun _ => True) hr trivial
  have src : At M sem P K D (Cfg.one T t c p o) (q, b) (q', true) :=
    ⟨D', τ, run, hl, nb, by rwa [eq_true (halt_disabled hn)]⟩
  exact return_no_test (E := K) (fits_one_iff.mp hf) sep hP
    (h.extra K D (q, b) t T o hd (start_halt hk b) ho hf P hP _ src)

-- With no autonomous divergence some finite sequence of steps exhausts the steps.
private theorem terminal {U : Type*} {L : Sys U} {u : U} (nd : ¬ L.Div u) :
    ∃ v, L.SReach u v ∧ ¬ ∃ w, L.step v w := by
  by_contra hn
  apply nd
  refine ⟨L.SReach u, .refl, fun v hv => .inr ?_⟩
  have : ∃ w, L.step v w := by
    by_contra stop
    exact hn ⟨v, hv, stop⟩
  obtain ⟨w, step⟩ := this
  exact ⟨w, step, hv.tail step⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem freeze (hr : (sys M sem E).SReach (D, σ, q) v) :
    (sys M sem (E.halt (fun _ => True))).Reach (D, σ, (q, true))
      (v.1, v.2.1, (v.2.2, true)) := by
  induction hr with
  | refl => exact .refl _
  | tail _ hs ih =>
    cases hs with
    | mk hf st fresh => exact ih.trans (.step (.mk hf st fresh))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem frozen_return {τ : Cfg A S W F X}
    (he : Ends M sem (E.halt (fun _ => True)) D (Cfg.one T t (Tree.ret x) p o)
      (q, true) τ (q, true)) : τ = Cfg.oneRet T t x p o := by
  obtain ⟨he, _, hr⟩ := he
  rcases hr.cases_head with eq | ⟨_, hs | ⟨_, hm⟩, rest⟩
  · have e := congrArg (fun u => u.2.1.pool.dom) eq
    exact (Finset.singleton_ne_empty t (e.trans he)).elim
  · obtain ⟨_, _, rfl⟩ := return_step hs
    rcases rest.cases_head with eq | ⟨_, hs | ⟨_, hm⟩, _⟩
    · exact (congrArg (fun u => u.2.1) eq).symm
    · exact (not_step_oneRet hs).elim
    · cases hm with
      | mk _ mv _ _ _ => cases mv.1
  · cases hm with
    | mk _ mv _ _ _ => cases mv.1

theorem finish (sep : Separates tests) (h : Order M sem tests Sp s c (Tree.ret x) p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).SReach (D, Cfg.one T t c p o, q) v) :
    ∃ D', (sys M sem E).SReach v (D', Cfg.oneRet T t x p o, q) := by
  obtain ⟨⟨D', τ, q'⟩, tail, stop⟩ := terminal (progress sep h hd hk ho hf hr.reach).1
  have run : (sys M sem E).SReach (D, Cfg.one T t c p o, q) (D', τ, q') :=
    Relation.ReflTransGen.trans hr tail
  have e : q' = q := sreach_env run
  subst q'
  have empty : τ.pool.dom = ∅ := by
    by_contra hl
    exact stop ((progress sep h hd hk ho hf run.reach).2 hl)
  have eq := frozen_return (h.base.shows.ends (E.halt (fun _ => True)) D (q, true) t T o
    hd (start_halt hk true) ho hf τ (q, true) ⟨empty, D', freeze run⟩)
  exact ⟨D', eq ▸ tail⟩

end SSA.Refinement.Observations.Proofs
