module

import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Defs
import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA.Thms

/-! Adversarial schedules on Neel Krishnaswami's standard SC pool.
The raw observer reuses a reserved ID without announcing a binder.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../docs/ssa/ssa-v2/comparisons/loop-stopping.md). -/

namespace SSA.LoopConversion.AttachedStopTest

open Designated.SC.Std Pool Nom SepAlg SilentTransfer
open scoped ProdAlg
noncomputable section

private abbrev F := (thr ℕ).Fml
private abbrev P := Part ℕ (Heap ℕ) F
private abbrev C := Cfg ℕ (model ℕ).sig (Heap ℕ) F Unit
private abbrev Code := (thr ℕ).Tr Unit
local instance : SepAlg (Tok ℕ F) := (inferInstance : NomSepAlg ℕ (Tok ℕ F)).toSepAlg
local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private abbrev M := (model ℕ).Mt
private abbrev sem := (thr ℕ).sem
private abbrev stash : P := (Heap.single 0 (.num 7), emp)
private abbrev owns : F := ⟨.pt 0 (.num 7), 0⟩
private abbrev empty : F := ⟨.emp, 0⟩
private abbrev D : Finset ℕ := {0, 1, 3}
private abbrev hand (Q : F) := hdl (Heap ℕ) 3 Q
private abbrev waitFor (i : ℕ) : Code := Tree.node ⟨.inr .join, i⟩ fun _ => Tree.ret ()
private abbrev letGo (i : ℕ) : Code := Tree.node ⟨.inr .detach, i⟩ fun _ => Tree.ret ()

-- The first mark requires a table fork using the same key. All
-- later marks are quiet. This observer tests the generic lemma only.
private def reuse : Pool.Env ℕ (Heap ℕ) F Unit where
  Q := P × ℕ
  part := Prod.fst
  move u B N l b v := B = ∅ ∧ N = ∅ ∧ b = true ∧ v.2 = u.2 + 1 ∧
    l = if u.2 = 0 then .node (.fork 3 empty) else .quiet

private abbrev net := sys M sem reuse
private abbrev q : reuse.Q := (emp, 0)
private abbrev parent (Q : F) (p : P) (k : ℕ → Code) : C :=
  Cfg.one Tbl.nil 1 (Tree.node ⟨.inr .fork, (Q, Q)⟩ (Sum.elim k fun _ => Tree.stopT)) p none
private abbrev live (Q : F) (p : P) (k : ℕ → Code) : C :=
  (((((parent Q p k).setThr 3 Tree.stopT p).withTbl (Tbl.nil.thIns 3 (Q, .running))).setThr 1 (k 3) (hand Q)).setTok 3 Q)
private abbrev done (Q : F) (p : P) (k : ℕ → Code) : C :=
  let σ := live Q p k
  ((σ.withTbl (σ.toTbl.thIns 3 (Q, .stopped p))).dropThr 3).dropTok 3

private theorem atStop (Q : F) (p : P) (k : ℕ → Code) :
    (live Q p k).pool.val 3 = some (Tree.stopT, p) :=
  (FMap.val_insert_of_ne _ (show 3 ≠ 1 by decide) _).trans (FMap.val_insert_self ..)

private theorem schedule (Q : F) (w : Heap ℕ) (k : ℕ → Code) (hw : supp w ⊆ ({0} : Finset ℕ))
    (post : (w, emp) ∈ sem Q) :
    let p : P := (w, emp)
    net.step ({0, 1}, parent Q p k, q) (D, live Q p k, q) ∧
      net.step (D, live Q p k, q) (D, done Q p k, q) ∧
      (net.Inf (D, live Q p k, q) ↔ net.Inf (D, done Q p k, q)) := by
  let p : P := (w, emp)
  have fz : FitsAt sem (parent Q p k) emp p := fitsAt_one (join_emp _)
  have st : Step M sem (parent Q p k) emp 1 {3} {3} (live Q p k) :=
    .fork (FMap.val_single_self ..) (thr_precise _) post (join_emp _) (by change 3 ∉ ({1} : Finset ℕ); simp)
      (Finset.notMem_empty _) (.fork 3 Q rfl (join_comm (join_emp _))) fz.prod (Finset.notMem_empty _)
  have dis : Disjoint {3} (({0, 1} : Finset ℕ) ∪ supp w) :=
    Disjoint.mono_right (Finset.union_subset_union_right hw) (by simp)
  have eq : ({0, 1} : Finset ℕ) ∪ {3} ∪ supp w = D := by
    rw [Finset.union_eq_left.mpr (hw.trans (by simp))]
    ext; simp [D]
  have go := EStep.mk (D := {0, 1}) (q := q) (part := reuse.part) fz st dis
  rw [eq] at go
  obtain ⟨z, fit, same⟩ := st.fitsAt_fst fz (by
    intro _ _ _ _ hit
    have h := FMap.val_single_self 1 ((Tree.node ⟨.inr .fork, (Q, Q)⟩
      (Sum.elim k fun _ => Tree.stopT) : Code), p)
    cases Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans hit))).1)
  have res : supp z.1 ⊆ D := by rw [same]; exact hw.trans (by simp [D])
  exact ⟨go, stop_marks (E := reuse) (M := M) (q := q) fit res (by simp [D])
    (atStop ..) (FMap.val_insert_self ..) (FMap.val_insert_self ..) post⟩

private abbrev active := live owns stash waitFor
private abbrev stopped := done owns stash waitFor
private abbrev joined := (stopped.withTbl (stopped.toTbl.thDel 3)).setThr 1 (Tree.ret ()) stash
private abbrev back := joined.withTbl (joined.toTbl.thIns 3 (empty, .running))
private abbrev both : P := (emp, (hand empty).2.1, FMap.empty, FMap.single 3 ⟨empty⟩)

private theorem post : stash ∈ sem owns := rfl

private theorem covered : supp (𝔸 := ℕ) stash.1 ⊆ {0} := by
  rw [Heap.supp_single, Val.supp_num]
  simp

private theorem go : net.step ({0, 1}, parent owns stash waitFor, q) (D, active, q) ∧
    net.step (D, active, q) (D, stopped, q) ∧ (net.Inf (D, active, q) ↔ net.Inf (D, stopped, q)) :=
  schedule owns stash.1 waitFor covered post

private theorem ticks {σ : C} {g : P} (fit : Fits sem σ g) (U : Finset ℕ) :
    net.Inf (U, σ, (g, 1)) := by
  obtain ⟨z, f⟩ := fit
  refine ⟨fun u => ∃ V k, u = (V, σ, (g, k+1)), ⟨U, 0, rfl⟩, ?_⟩
  rintro _ ⟨V, k, rfl⟩
  have inc : net.move (V, σ, (g, k+1)) true (V ∪ ∅ ∪ supp z.1, σ, (g, k+2)) :=
    .mk f ⟨rfl, rfl, rfl, rfl, by simp⟩ (.quiet rfl) ⟨z, f⟩ (Finset.disjoint_empty_left _)
  exact ⟨_, _, .refl _, inc, _, k+1, rfl⟩

private theorem afterStop : Fits sem stopped emp := by
  have init : Fits sem (parent owns stash waitFor) emp := ⟨_, fitsAt_one (join_emp _)⟩
  exact fits_reach ((Sys.Reach.step go.1).trans (.step go.2.1)) init

private theorem oldDenied : ¬ ∃ U τ, Step M sem active emp 1 ∅ U τ := by
  rintro ⟨U, τ, st⟩
  have ht : active.pool.val 1 = some (waitFor 3, hand owns) := FMap.val_insert_self ..
  obtain ⟨_, _, _, _, _, act, _⟩ := st.join_inv ht
  obtain ⟨_, _, _, hit, _⟩ := act.join_inv
  have old : active.th.val 3 = some (owns, .running) := FMap.val_insert_self ..
  rw [old] at hit
  cases hit

private theorem returns : ∃ U V,
    net.step (D, stopped, q) (U, joined, q) ∧
    net.move (U, joined, q) true (V, back, (both, 1)) ∧
    back.th.val 3 = some (empty, .running) ∧ back.pool.val 1 = some (Tree.ret (), stash) ∧
    net.Inf (V, back, (both, 1)) := by
  have ht : stopped.pool.val 1 = some (waitFor 3, hand owns) :=
    (FMap.val_erase_of_ne _ (show 1 ≠ 3 by decide)).trans (FMap.val_insert_self ..)
  have item : stopped.th.val 3 = some (owns, .stopped stash) := FMap.val_insert_self ..
  have st : Step M sem stopped emp 1 ∅ (supp stash) joined :=
    .join ht (.join 3 owns stash (join_comm (join_emp _)) item (join_comm (join_emp _)))
  obtain ⟨z, hz⟩ := afterStop
  let U := D ∪ supp stash ∪ supp z.1
  have call : net.step (D, stopped, q) (U, joined, q) := .mk hz st (Finset.disjoint_empty_left _)
  obtain ⟨w, fw, _, less⟩ := st.fitsAt hz
  have gone : 3 ∉ w.2.2.2.dom := by
    intro hit
    rcases Finset.mem_union.mp (less hit) with h | h
    · obtain ⟨_, yes⟩ := FMap.mem_dom_iff.mp h
      rw [hz.agree.stopped _ _ _ item] at yes
      cases yes
    rw [supp_prod stash.1 stash.2, supp_emp (L := Tok ℕ F), Finset.union_empty] at h
    have bad := covered h
    simp at bad
  have pair : Join (hand empty) (runTok (Heap ℕ) 3 empty) both :=
    ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩
  have act : EAct sem joined.toTbl emp (.fork 3 empty) back.toTbl both :=
    .fork _ _ (.fork _ _ (FMap.val_erase_self ..) (join_comm (join_emp _))) pair
  have fit := V76b54c82.SC.Pool.fej_fork_fitsAt act fw gone
  have disj : Disjoint {3} (joined.pool.dom ∪ joined.out.dom) := by
    change Disjoint {3} (insert 1 (active.pool.dom.erase 3) ∪ ∅)
    simp
  have mark : net.move (U, joined, q) true (U ∪ ∅ ∪ supp w.1, back, (both, 1)) :=
    .mk fw ⟨rfl, rfl, rfl, rfl, rfl⟩ (.node act disj) fit (Finset.disjoint_empty_left _)
  exact ⟨U, _, call, mark, FMap.val_insert_self .., FMap.val_insert_self .., ticks fit _⟩

private theorem inhabited : stash ≠ emp ∧ net.Inf (D, active, q) ∧ net.Inf (D, stopped, q) := by
  have note : stash ≠ emp := by
    intro h
    have e := congrArg (fun b : P => b.1.dom) h
    change ({0} : Finset ℕ) = ∅ at e
    simp at e
  obtain ⟨_, _, call, mark, _, _, more⟩ := returns
  have yes := go.2.2.mpr (more.of_reach ((Sys.Reach.step call).trans (.move mark)))
  exact ⟨note, yes, go.2.2.mp yes⟩

-- A detach can race only with an empty deposit. Compare configurations
-- after both orders of the two steps, without projecting the tables.
private abbrev ready := live empty emp letGo
private abbrev early := done empty emp letGo
private abbrev release (σ : C) := (σ.withTbl (σ.toTbl.thDel 3)).setThr 1 (Tree.ret ()) emp
private abbrev late := ((release ready).dropThr 3).dropTok 3

private theorem race : ∃ U V W,
    net.step (D, ready, q) (D, early, q) ∧ net.step (D, early, q) (U, late, q) ∧
    net.step (D, ready, q) (V, release ready, q) ∧ net.step (V, release ready, q) (W, late, q) := by
  obtain ⟨first, stop, _⟩ := schedule empty emp letGo (by simp [supp_emp]) rfl
  have init : Fits sem (parent empty emp letGo) emp := ⟨_, fitsAt_one (join_emp _)⟩
  obtain ⟨_, fr⟩ := fits_reach (Sys.Reach.step first) init
  obtain ⟨_, fe⟩ := fits_reach (Sys.Reach.step stop) ⟨_, fr⟩
  have ht : ready.pool.val 1 = some (letGo 3, hand empty) := FMap.val_insert_self ..
  have he : early.pool.val 1 = some (letGo 3, hand empty) :=
    (FMap.val_erase_of_ne _ (show 1 ≠ 3 by decide)).trans ht
  have e : Step M sem early emp 1 ∅ ∅ (release early) :=
    .detach he (.detach 3 empty (.stopped emp) (join_comm (join_emp _)) (fun _ h => h) (FMap.val_insert_self ..) rfl)
  have l : Step M sem ready emp 1 ∅ ∅ (release ready) :=
    .detach ht (.detach 3 empty .running (join_comm (join_emp _)) (fun _ h => h) (FMap.val_insert_self ..) rfl)
  have hs : (release ready).pool.val 3 = some (Tree.stopT, emp) :=
    (FMap.val_insert_of_ne _ (show 3 ≠ 1 by decide) _).trans (atStop ..)
  rw [Tree.stopT_eq] at hs
  have last : Step M sem (release ready) emp 3 ∅ ∅ late :=
    .stopRest hs (FMap.val_insert_self ..) rfl (FMap.val_erase_self ..) (join_emp _)
  have same : release early = late := by
    have table : (release early).toTbl = late.toTbl := Tbl.thDel_thIns_self ..
    have jobs : (release early).pool = late.pool :=
      (fmap_erase_insert_comm _ (show 1 ≠ 3 by decide) _).symm
    exact Cfg.mk.injEq .. |>.mpr ⟨table, jobs, rfl, rfl, rfl⟩
  rw [same] at e
  obtain ⟨_, fl⟩ := l.fits ⟨_, fr⟩
  exact ⟨_, _, _, stop, .mk fe e (Finset.disjoint_empty_left _), .mk fr l (Finset.disjoint_empty_left _),
    .mk fl last (Finset.disjoint_empty_left _)⟩

end
end SSA.LoopConversion.AttachedStopTest
