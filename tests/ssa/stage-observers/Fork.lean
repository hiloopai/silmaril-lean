module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.StageDemand.Heap.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-! Peer scheduling on Neel Krishnaswami's standard SC heap.
The principal can always fork again. It never leaves the active pool. -/

namespace SSA.Pool.StageObservers.Fork

open Nom SepAlg
open StageForward (Full Active)
open StageDemand.Example (D E Y M S R)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev Code (X : Type) := Tree (thrSigF ℕ (Std.Fml ℕ) S).R X
abbrev P : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev stop {X : Type} : Code X := Tree.node ⟨.inr .stop, PUnit.unit⟩ (fun _ => ⊥)
abbrev fork {X : Type} (c : Code X) : Code X :=
  Tree.node ⟨.inr .fork, (P, P)⟩ (Sum.elim (fun _ => c) (fun _ => stop))
def body (_ : Unit) : Code (Y ⊕ Unit) := fork (Tree.ret (.inr ()))
abbrev loop := Tree.dagger body ()
abbrev σ := Cfg.one Tbl.nil 0 loop (emp : R) none
abbrev first : Full S E := (D, σ, .num 1)
abbrev J (_ : Finset ℕ) : Set (Unit × R) := Set.univ

private theorem unfoldLoop : loop = fork loop := by
  unfold loop
  conv_lhs => rw [Tree.dagger_fix, body, fork]
  erw [Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (i | u)
  · exact Tree.ret_bind ..
  · change Tree.bind stop _ = stop
    erw [stop, Tree.bind_node]
    exact congrArg _ (funext (fun _ => Tree.bot_bind _))

private theorem stop_fixed (π : FinPerm ℕ) : π • (stop : Code (Y ⊕ Unit)) = stop := by
  erw [stop, Tree.smul_node_mk]
  exact congrArg _ (funext (fun _ => Tree.smul_bot π))

private theorem fixed (π : FinPerm ℕ) : π • body () = body () := by
  erw [body, fork, Tree.smul_node_mk]
  refine congrArg _ (funext ?_)
  rintro (i | u)
  · exact Tree.smul_ret π _
  · exact stop_fixed π

private theorem unit_mem : (emp : R) ∈ Std.Fml.sem P := Std.Body.mem_sem_emp.mpr rfl

private theorem valid (K : Finset ℕ) (p : R) :
    ValidRuns M Std.Fml.sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (body ()) p := by
  have h := StageDemand.Example.assumptions.1
  refine ValidRuns.fork h.w1 h.pers h.equiv h.noInv h.semEq (fun π _ => fixed π)
    (Std.precise P) ⟨emp, p, unit_mem, join_comm (join_emp p)⟩ ?_ ?_
  · intro a _ pc pp mem _
    exact ValidRuns.stop (fun _ _ _ => subset_rfl) (fun π _ => stop_fixed π) mem
  · exact fun _ _ _ _ _ _ _ _ => ValidRuns.ret (fun π _ => Tree.smul_ret π _) (fun _ _ => True.intro)

private theorem st : Start E D Tbl.nil 0 emp none (.num 1) := by
  obtain ⟨_, _, _, _, _, _, start, _⟩ := StageDemand.Example.assumptions
  exact { start with state := fun _ _ => rfl }

private theorem fit : FitsAt Std.Fml.sem σ emp emp := fitsAt_one (join_emp emp)

/-- The principal never leaves, even on paths without a marked continuation. -/
theorem stays {v : Full S E} (path : (sys M Std.Fml.sem E).Reach first v) :
    ∃ p, v.2.1.pool.val 0 = some (loop, p) := by
  induction path with
  | refl => exact ⟨emp, FMap.val_single_self _ _⟩
  | tail pre edge ih =>
    obtain ⟨p, hit⟩ := ih
    rcases edge with hs | ⟨_, hm⟩
    · cases hs with
      | @mk _ _ _ _ i _ _ _ _ step fresh =>
        by_cases same : i = 0
        · subst i
          rw [unfoldLoop] at hit
          obtain ⟨_, _, p', _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step.fork_inv hit
          exact ⟨p', FMap.val_insert_self ..⟩
        · have res := reach_names pre st.id
          have no := fun k => Finset.disjoint_left.mp fresh k (Finset.mem_union_left _ res)
          exact ⟨p, (step.pool_val_other (Ne.symm same) no).trans hit⟩
    · cases hm with
      | mk _ _ move _ _ => exact ⟨p, move.pool_eq.symm ▸ hit⟩

private theorem marks (v : Full S E) (hq : v.2.2 = (.num 1 : Y))
    (fits : Fits Std.Fml.sem v.2.1 emp) : (peers M Std.Fml.sem E 0).Inf v := by
  refine ⟨fun s => s.2.2 = (.num 1 : Y) ∧ Fits Std.Fml.sem s.2.1 emp, ⟨hq, fits⟩, ?_⟩
  rintro ⟨K, r, q⟩ ⟨rfl, z, hz⟩
  refine ⟨_, (K ∪ ∅ ∪ supp z.1, r, .num 1), .refl _, ?_, rfl, z, hz⟩
  exact EMove.mk hz ⟨rfl, rfl, rfl, rfl, .inr ⟨rfl, rfl⟩⟩ (.quiet rfl)
    ⟨z, hz⟩ (Finset.disjoint_empty_left _)

/-- Thread 0 forks thread 1. Scheduling 1 changes its entry from
running to stopped. The suffix keeps marking without scheduling 0. -/
theorem trace : ∃ v w, (sys M Std.Fml.sem E).step first v ∧
    (peers M Std.Fml.sem E 0).step v w ∧ v.2.1.th.val 1 = some (P, .running) ∧
    w.2.1.th.val 1 = some (P, .stopped emp) ∧ (peers M Std.Fml.sem E 0).Inf w := by
  let r := ((((σ.setThr 1 stop emp).withTbl (Tbl.nil.thIns 1 (P, .running))).setThr
    0 loop (hdl (Heap ℕ) 1 P)).setTok 1 P)
  have hit : σ.pool.val 0 = some (fork loop, emp) :=
    (FMap.val_single_self _ _).trans (congrArg (fun c => some (c, emp)) unfoldLoop)
  have spawn : Step M Std.Fml.sem σ emp 0 {1} {1} r := by
    exact Step.fork hit (Std.precise P) unit_mem (join_emp emp) (by simp [σ, Cfg.one])
      (Finset.notMem_empty _) (.fork _ _ (FMap.val_empty 1) (join_comm (join_emp _)))
      fit.prod (Finset.notMem_empty _)
  let v : Full S E := (D ∪ {1} ∪ supp (emp : Heap ℕ), r, .num 1)
  have up : (sys M Std.Fml.sem E).step first v :=
    EStep.mk (part := E.part) (q := .num 1) fit spawn (by
      change Disjoint ({1} : Finset ℕ) (D ∪ supp (emp : Heap ℕ))
      simp [D, supp_emp])
  have child : r.pool.val 1 = some (stop, emp) :=
    (FMap.val_insert_of_ne _ (by decide : 1 ≠ 0) _).trans (FMap.val_insert_self ..)
  have run : r.th.val 1 = some (P, .running) := FMap.val_insert_self ..
  obtain ⟨z, hz⟩ := spawn.fits ⟨_, fit⟩
  have down := Step.stop (M := M) (g := emp) child (FMap.val_insert_self ..) run unit_mem
  refine ⟨v, _, up, PeerStep.mk (by decide : 1 ≠ 0) hz down (Finset.disjoint_empty_left _),
    run, FMap.val_insert_self .., marks _ rfl (down.fits ⟨z, hz⟩)⟩

/-- F0 has no departure witness, yet a single threshold works for all continuations. -/
theorem uniformCut : Active M Std.Fml.sem E 0 first ∧ ¬ NeedsPrincipal M Std.Fml.sem E 0 first ∧
    ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ d : Unit → Code Y,
      Infs M Std.Fml.sem E D (Cfg.one Tbl.nil 0 (Tree.cutOff body d n ()) emp none) (.num 1) := by
  obtain ⟨v, w, spawn, stopStep, _, _, hi⟩ := trace
  have tail : (peers M Std.Fml.sem E 0).Inf v := .of_reach (.step stopStep) hi
  refine ⟨fun v reach _ => FMap.mem_dom_of_eq_some (stays reach).choose_spec,
    fun h => h v (.step spawn) tail, ?_⟩
  have h := StageDemand.Example.assumptions.1
  exact cutoff_of_peers (sd := ∅) (J := J) h.w1 h.pers h.equiv h.noInv h.semEq
    (fun _ _ _ => subset_rfl) (fun π _ _ => fixed π) (fun K _ p _ _ _ => valid K p)
    (Finset.empty_subset _) (fun _ _ => rfl) True.intro st ⟨_, fit⟩ (.step spawn) tail

end
end SSA.Pool.StageObservers.Fork
