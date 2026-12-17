module

import Silmaril.SSA.DeterministicThroughBind.Thms

/-! Historical T4 and T5 in Neel Krishnaswami's *ssa-v2*.
Lock 0 and parent 1 are distinct natural numbers. See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Pool SSA.SepAlg SSA.DeterministicThroughBind
open scoped SSA.ProdAlg

noncomputable local instance : SepAlg (Lock.Resource ℕ) :=
  (inferInstance : NomSepAlg ℕ (Lock.Resource ℕ)).toSepAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "sem" => Std.Fml.sem
local notation "names" => ({0, 1} : Finset ℕ)
local notation "p" => Lock.whole (0 : ℕ)
local notation "idle" => Pool.Env.still Unit (emp : Lock.Resource ℕ)
local notation "T" => heldTbl (W := Heap ℕ) 0 (Refinement.OpenLock.Standard.emptyInv ℕ)

-- The two endpoints disagree on divergence even if no name must be fixed.
example :
    let σ := Cfg.one T 1 (Lock.together 0 ()) p none
    let u := (names, σ, PUnit.unit)
    Start idle names T 1 p none PUnit.unit ∧ FitsAt sem σ emp p ∧
    ∃ K τ, (sys M sem idle).SReach u (K, τ, PUnit.unit) ∧ τ.pool.dom = ∅ ∧
      ∀ G, ¬ ShLeB387 M sem idle G u (K, τ, PUnit.unit) := by
  intro σ u
  have fit : FitsAt sem σ emp p := Lock.fits 0 1 _
  obtain ⟨⟨K, τ, run, empty⟩, div⟩ :=
    Lock.together_runs (E := idle) (D := names) (q := PUnit.unit) ⟨_, fit⟩
  exact ⟨Lock.start (by simp) (by simp), fit, K, τ, run, empty,
    fun _ h => no_div_of_through_empty (fun _ _ _ _ _ h => h) empty h div⟩

-- This prefix distinguishes the two predicates and its intermediate post is inhabited.
example : DetThru M sem names (Lock.first 0 ()) p ∧
    ¬ DetThruDone M sem names (Lock.first 0 ()) p ∧
    ((), Lock.share 0 true) ∈ Lock.mid 0 names :=
  ⟨Lock.first_through, Lock.first_not_done (by simp), _, join_comm (join_emp _)⟩

-- Membership can be tested at any later reservation since the post is constant.
example (K H : Finset ℕ) (sub : names ⊆ K) (r : Lock.Resource ℕ) (h : ((), r) ∈ Lock.mid 0 H) :
    DetThru M sem K (Lock.next 0 ()) r ∧
      ¬ DetThru M sem names (Tree.bind (Lock.first 0 ()) (Lock.next 0)) p := by
  obtain ⟨_, _, _, _, next, _, bad⟩ := Lock.seq_counterexample (show 0 ∈ names by simp)
  exact ⟨(next K sub () r h).2, bad⟩

-- The loop fails even though both rounds have valid instances and bottom
-- after two unfoldings cannot change the resulting tree.
example :
    let b := Lock.body (0 : ℕ)
    (true, Lock.share 0 true) ∈ Lock.invariant 0 names ∧
    Tree.dagF b (Tree.dagF b (fun _ => ⊥)) false = Tree.dagger b false ∧
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) names (Tree.dagger b false) p ∧
      ¬ DetThru M sem names (Tree.dagger b false) p := by
  obtain ⟨_, _, _, _, _, _, valid, bad⟩ := Lock.loop_counterexample (show 0 ∈ names by simp)
  exact ⟨⟨by simp, _, join_comm (join_emp _)⟩,
    (Lock.twice 0 _).trans (Lock.dagger_eq 0).symm, valid, bad⟩
