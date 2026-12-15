module

public import Silmaril.SSA.PoolBisimCounter.Defs
public import Silmaril.SSA.Krishnaswami.Thread.BisimLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
import Silmaril.Proofs.SSA.PoolBisimCounter.Actions

/-! New first-segment argument using Neel Krishnaswami's runs along frames. -/

public section

namespace Silmaril.Proofs.SSA.PoolBisimCounter

open _root_.SSA Nom SepAlg Silmaril.SSA.PoolBisimCounter

private theorem fixed_perform (π : FinPerm ℤ) (k : Op) {c : Thread} (hc : π • c = c) :
    π • perform k c = perform k c := by
  unfold perform
  refine (Tree.smul_node_mk (S := thrSigF ℤ Unit sig) π (.inl k) () (fun _ => c)).trans ?_
  rw [hc]
  rfl

private theorem fixed_waiting (π : FinPerm ℤ) : π • waiting = waiting :=
  fixed_perform π .halt (Tree.smul_ret π ())

private theorem fixed_growing (π : FinPerm ℤ) : π • growing = growing :=
  fixed_perform π .grow (fixed_waiting π)

private theorem fixed_child (π : FinPerm ℤ) : π • child = child :=
  fixed_perform π .check (Tree.smul_bot π)

private theorem fixed_spawn (π : FinPerm ℤ) {c : Thread} (hc : π • c = c) :
    π • spawn c = spawn c := by
  unfold spawn
  refine (Tree.smul_node_mk (S := thrSigF ℤ Unit sig) π (.inr .fork) ((), ())
    (Sum.elim (fun _ => c) (fun _ => child))).trans ?_
  apply congrArg (SSA.Tree.node _)
  funext r
  cases r with
  | inl _ => exact hc
  | inr _ => exact fixed_child π

theorem supported :
    Supports (∅ : Set ℤ) (spawn growing) ∧ Supports (∅ : Set ℤ) (spawn waiting) :=
  ⟨fun π _ => fixed_spawn π (fixed_growing π), fun π _ => fixed_spawn π (fixed_waiting π)⟩

private abbrev Segment := Tree sig.R (Tree.End ℤ Unit sig Unit)

variable {mode : Halt} {E : Env ℤ ℕ} {D B N : Finset ℤ} {q q' : E.Q} {h h' : ℕ}
  {c c' : SSA.Tree sig.R (Tree.End ℤ Unit sig Unit)}

/- Every machine step is nameless. Erasing the steps retains the environment's
moves, including their names and marks, even at a different initial resource. -/
private theorem erase_steps (r : (machine mode).ARuns E D c h q B N c' h' q')
    (t : Segment) (v : ℕ) : (machine mode).ARuns E D t v q B N t v q' := by
  induction r with
  | refl => exact .refl _ _ _ _
  | @step D c c₁ c₂ h h₁ w w₁ h₂ q q₂ B B' N _ hs _ _ _ ih =>
    obtain ⟨a, κ, O, b, _, _, _, hB, _⟩ := hs
    have hb : B = ∅ := Finset.subset_empty.mp (by rwa [supp_pair] at hB)
    simpa only [hb, Finset.union_empty, Finset.empty_union] using ih
  | move hm _ hd _ _ ih =>
    exact .move hm (show Join v _ (v + _) from rfl) hd (by simp [supp_state]) ih

private theorem transfer_infs (hi : (machine mode).AInfs E D c h q) (t : Segment) (v : ℕ) :
    (machine mode).AInfs E D t v q := by
  refine Machine.AInfs.coind (fun D _ _ q => ∃ (c : Segment) (h : ℕ), (machine mode).AInfs E D c h q)
    ⟨c, h, hi⟩ ?_
  rintro D t v q ⟨c, h, hi⟩
  obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, hr, hm, _, hd, _, hi'⟩ := hi.unfold
  exact ⟨B, N, t, v, q₁, N₀, q₂, v + E.frame q₂, erase_steps hr t v,
    hm, rfl, hd, by simp [supp_state], c₁, h₁, hi'⟩

/- The only possible change of parent tree is growing to waiting. -/
private theorem cut_perform (k : Op) (t : Thread) :
    Tree.cut (perform k t) = SSA.Tree.node (⟨k, ()⟩ : sig.Act) (fun _ => Tree.cut t) :=
  Tree.cut_node (S := sig) k () (fun _ => t)

private theorem waiting_no_step {w w' : ℕ} :
    ¬ (machine mode).Step (Tree.cut waiting) w B c' w' := by
  rw [waiting, cut_perform, Machine.step_node_iff]
  rintro ⟨_, ha, _⟩
  exact halt_no_step mode ha

private theorem growing_step {w w' : ℕ}
    (hs : (machine mode).Step (Tree.cut growing) w B c' w') : c' = Tree.cut waiting := by
  rw [growing, cut_perform, Machine.step_node_iff] at hs
  obtain ⟨_, _, _, he⟩ := hs
  exact he

private theorem parent_runs (r : (machine mode).ARuns E D c h q B N c' h' q') :
    c = Tree.cut growing ∨ c = Tree.cut waiting → c' = Tree.cut growing ∨ c' = Tree.cut waiting := by
  induction r with
  | refl => exact id
  | move _ _ _ _ _ ih => exact ih
  | step _ hs _ _ _ ih =>
    rintro (rfl | rfl)
    · exact ih (.inr (growing_step hs))
    · exact (waiting_no_step hs).elim

private theorem waiting_no_div : ¬ (machine mode).ADiv E D (Tree.cut waiting) h q := by
  intro hd
  rcases hd.unfold with hb | ⟨_, _, _, _, _, _, hs, _⟩
  · rw [waiting, cut_perform] at hb
    exact Tree.bot_ne_node _ _ hb.symm
  · exact waiting_no_step hs

private theorem growing_no_div : ¬ (machine mode).ADiv E D (Tree.cut growing) h q := by
  intro hd
  rcases hd.unfold with hb | ⟨_, _, _, _, _, _, hs, _, _, hd'⟩
  · rw [growing, cut_perform] at hb
    exact Tree.bot_ne_node _ _ hb.symm
  · rw [growing_step hs] at hd'
    exact waiting_no_div hd'

private theorem parent_half {ρ : Finset ℤ → Tree.End ℤ Unit sig Unit →
    Tree.End ℤ Unit sig Unit → ℕ → Prop} (hc : c = Tree.cut growing ∨ c = Tree.cut waiting) :
    (machine mode).RelHalf ρ D c c' h where
  exits := by
    intro E _ D q _ _ _ _ B N x h' q' he
    rcases parent_runs he.runs hc with e | e
    · rw [growing, cut_perform] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
    · rw [waiting, cut_perform] at e
      exact (Tree.ret_ne_node _ _ _ e).elim
  covers := by
    rintro E _ D q _ _ _ _ q' ⟨_, _, _, hr⟩
    obtain ⟨B, N, r, _⟩ := Machine.ARuns.of_reach hr
    exact (erase_steps r c' h).covers
  divAt := by
    rintro E _ D q _ _ _ _ q' ⟨_, _, _, hr, hd⟩
    obtain ⟨B, N, r, _⟩ := Machine.ARuns.of_reach hr
    rcases parent_runs r hc with rfl | rfl
    · exact (growing_no_div hd).elim
    · exact (waiting_no_div hd).elim
  infs := fun _ _ _ _ _ _ _ _ hi => transfer_infs hi c' h

theorem parents_bisim (mode : Halt) : (machine mode).Bisim growing waiting :=
  Machine.Bisim.fold ⟨⟨∅, fun π _ => fixed_growing π⟩, ⟨∅, fun π _ => fixed_waiting π⟩,
    fun _ _ _ _ _ => ⟨parent_half (.inl rfl), parent_half (.inr rfl)⟩⟩

theorem spawn_bisim (mode : Halt) : (machine mode).Bisim (spawn growing) (spawn waiting) := by
  refine Machine.Bisim.thr ⟨∅, fun π _ => fixed_spawn π (fixed_growing π)⟩
    ⟨∅, fun π _ => fixed_spawn π (fixed_waiting π)⟩ ?_
  intro r
  cases r with
  | inl _ => exact parents_bisim mode
  | inr _ => exact Machine.Bisim.refl ⟨∅, fun π _ => fixed_child π⟩

/-- The scheduler can pick the child first. Its fault masks every other
schedule in `Machine.out`, including one that diverges. -/
theorem masked_out (mode : Halt) (parent : Thread)
    (hp : ∃ D : Finset ℤ, Supports (↑D : Set ℤ) (spawn parent)) :
    (machine mode).withSched.out (run (St.init (Tree.forget (spawn parent)))) 0 = none := by
  let σ := St.init (Tree.forget (spawn parent))
  obtain ⟨D, hD⟩ := hp
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℤ) σ)
  have ht := St.tree_init_main ⟨D, Tree.forget_supports hD⟩
  let τ := (σ.setTree Thr.main (Tree.forget parent)).addThr a (Tree.forget child)
  have hs : (machine mode).PoolStep σ 0 {a} τ 0 := by
    have hn := Tree.forget_node (𝔸 := ℤ) (Fml := Unit) (S := sig) (.inr .fork) ((), ())
      (Sum.elim (fun _ => parent) (fun _ => child))
    exact .fork (ht.trans (congrArg some hn)) ha (by simp [supp_state])
  have hc : τ.tree (.inl a) = some (Tree.forget child) :=
    St.tree_addThr_self _ a ⟨∅, Tree.forget_supports (fun π _ => fixed_child π)⟩
  have hf : (machine mode).PoolFault τ 0 := by
    have hn := Tree.forget_node (𝔸 := ℤ) (Fml := Unit) (S := sig) (.inl .check) ()
      (fun _ => (⊥ : Thread))
    exact .base (hc.trans (congrArg some hn)) rfl
  have h := Machine.faults_of_poolFaults (equivariant mode) ⟨τ, 0, .step hs (.refl _ _), hf⟩
  exact ite_eq_left h

end Silmaril.Proofs.SSA.PoolBisimCounter
