module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms

/-! An enabled stop consumes the sole thread. This proof adapts
Neel Krishnaswami's invariant for a single return, `Pool.reach_ret`. -/

public section
namespace SSA.RunEffects.Reserved.StopProofs

universe u
open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {p : Part A W F}
  {κ : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}

omit [Nominal A X] in
private theorem pool_empty {σ τ : Cfg A S W F X} {t : A} {B N : Finset A} {g : Part A W F}
    (h : Step M sem σ g t B N τ)
    (single : σ.pool = FMap.single t (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    τ.pool.dom = ∅ := by
  have ht : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p) := by
    rw [single]
    exact FMap.val_single_self _ _
  cases h with
  | stop => simp [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, single]
  | stopRest => simp [Cfg.dropTok, Cfg.setRest, Cfg.dropThr, single]
  | ret hr => exact (Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (hr.symm.trans ht))).1).elim
  | base hr _ _ _ _ | fork hr _ _ _ _ _ _ _ _ | join hr _ | detach hr _ | newlock hr _
  | acquire hr _ | release hr _ | destroy hr _ =>
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (hr.symm.trans ht))).1

omit [Nominal A X] in
private theorem reach_stop {E : Pool.Env A W F X} {v v' : Finset A × Cfg A S W F X × E.Q} {t : A}
    (hr : (sys M sem E).Reach v v') (fit : Fits sem v.2.1 (E.part v.2.2))
    (single : v.2.1.pool = FMap.single t (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) :
    Fits sem v'.2.1 (E.part v'.2.2) ∧
      (v'.2.1.pool.dom = ∅ ∨ v'.2.1.pool = FMap.single t (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) := by
  induction hr with
  | refl => exact ⟨fit, .inr single⟩
  | tail _ tr ih =>
    rcases tr with hs | ⟨_, mv⟩
    · obtain ⟨_, step, _⟩ := hs
      refine ⟨step.fits ih.1, .inl ?_⟩
      have mem := step.mem_pool
      rcases ih.2 with gone | here
      · rw [gone] at mem
        exact (Finset.notMem_empty _ mem).elim
      · dsimp only at here
        rw [here, FMap.dom_single, Finset.mem_singleton] at mem
        subst mem
        exact pool_empty step here
    · obtain ⟨_, _, move, fits, _⟩ := mv
      refine ⟨fits, ?_⟩
      rw [move.pool_eq]
      exact ih.2

variable [∀ k, Nominal A (S.Arg k)]
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)} {D : Finset A}

theorem nb_stop
    (hv : ValidRuns M sem Post Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p) :
    Pool.NbR M sem Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p := by
  apply nbR_iff.mpr
  rintro E _ K q t T o sub init tok fit q' ⟨K', σ, hr, live, dead⟩
  obtain ⟨⟨_, fits⟩, gone | here⟩ := reach_stop (t := t) (κ := κ) (p := p) hr fit rfl
  · exact live gone
  · have ok := hv.runs E K q t T o sub init tok fit K' σ q' hr
    apply not_dead_thr (t := t) (κ := κ) (p := p) fits ok.nofault _
      (fun e => ThrKind.noConfusion e) (fun e => ThrKind.noConfusion e) dead
    rw [here]
    exact FMap.val_single_self ..

end SSA.RunEffects.Reserved.StopProofs
