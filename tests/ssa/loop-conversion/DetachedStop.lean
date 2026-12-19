module

import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Defs
import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA.Thms

/-! Adversarial client of the stop lemma in Neel Krishnaswami's
pool semantics. An unnamed observer deliberately reuses a key.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../docs/ssa/ssa-v2/comparisons/loop-detached.md). -/

namespace SSA.LoopConversion.DetachedStopTest

open Designated.SC.Std Pool Nom SepAlg SilentTransfer
open scoped ProdAlg
noncomputable section

private abbrev P := Part ℕ (Heap ℕ) Unit
local instance : SepAlg (Tok ℕ Unit) := (inferInstance : NomSepAlg ℕ (Tok ℕ Unit)).toSepAlg
local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private abbrev C := Cfg ℕ (model ℕ).sig (Heap ℕ) Unit Unit
private abbrev sem : Unit → Set P := fun _ => Set.univ
private abbrev stash : P := (Heap.single 0 (.num 7), emp)
private abbrev active : C := Cfg.one Tbl.nil 3 Tree.stopT stash (some ())
private abbrev stopped : C := ((active.dropThr 3).setRest stash).dropTok 3
private abbrev names : Finset ℕ := {0, 3}
private abbrev startPart : P := (stash.1, (runTok (Heap ℕ) 3 ()).2)

-- Every mark advances the counter. Raw observers need not announce
-- new names. The reuse below would be disallowed for named observers.
private def counter : Pool.Env ℕ (Heap ℕ) Unit Unit where
  Q := P × ℕ
  part := Prod.fst
  move u B N _ b v := B = ∅ ∧ N = ∅ ∧ b = true ∧ v.2 = u.2 + 1

private abbrev sysC := sys (model ℕ).Mt sem counter

private theorem initial : FitsAt sem active emp startPart := fitsAt_one (join_emp _)

private theorem going (n : ℕ) :
    sysC.step (names, active, (emp, n)) (names, stopped, (emp, n)) ∧
      (sysC.Inf (names, active, (emp, n)) ↔ sysC.Inf (names, stopped, (emp, n))) := by
  have covered : supp (𝔸 := ℕ) startPart.1 ⊆ names := by
    change supp (Heap.single 0 (.num 7) : Heap ℕ) ⊆ _
    rw [Heap.supp_single, Val.supp_num]
    simp [names]
  exact stopRest_marks (M := (model ℕ).Mt) (E := counter) (q := (emp, n))
    initial covered (show 3 ∈ names by simp [names]) (FMap.val_single_self ..)
    (FMap.val_single_self ..) rfl (Set.mem_univ _) (join_emp _)

private theorem counts {σ : C} {g : P} (fit : Fits sem σ g) (D : Finset ℕ) (n : ℕ) :
    sysC.Inf (D, σ, (g, n)) := by
  obtain ⟨z, f⟩ := fit
  refine ⟨fun u => ∃ U k, u = (U, σ, (g, k)), ⟨D, n, rfl⟩, ?_⟩
  rintro _ ⟨U, k, rfl⟩
  have inc : sysC.move (U, σ, (g, k)) true (U ∪ ∅ ∪ supp z.1, σ, (g, k+1)) :=
    .mk f ⟨rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨z, f⟩ (Finset.disjoint_empty_left _)
  exact ⟨_, _, .refl _, inc, _, _, rfl⟩

-- One run never schedules the worker. The other schedules it first.
private theorem noFairness (n : ℕ) : sysC.Inf (names, stopped, (emp, n)) :=
  (going n).2.mp (counts ⟨_, initial⟩ names n)

private theorem after : FitsAt sem stopped emp stash := by
  have slots : stopped.slots = {Slot.rest, Slot.env} := by
    have pool : stopped.pool.dom = ∅ := Finset.erase_singleton _
    have token : stopped.tok.dom = ∅ := Finset.erase_singleton _
    have tabL : stopped.lk.dom = ∅ := rfl
    have tabT : stopped.th.dom = ∅ := rfl
    have out : stopped.out.dom = ∅ := rfl
    simp only [Cfg.slots, pool, token, tabL, tabT, out, Finset.image_empty, Finset.empty_union]
    rfl
  have prod : BigJoin (stopped.part emp) stopped.slots stash := by
    rw [slots]
    exact .insert (by simp) (.singleton ..) (join_emp _)
  have atStop : active.pool.val 3 = some (Tree.stopT, stash) := FMap.val_single_self ..
  rw [Tree.stopT_eq] at atStop
  have step : Step (model ℕ).Mt sem active emp 3 ∅ ∅ stopped :=
    .stopRest atStop (FMap.val_single_self ..) (Set.mem_univ _) rfl (join_emp _)
  obtain ⟨z, ok⟩ := step.fits ⟨_, initial⟩
  rw [ok.prod.func prod] at ok
  exact ok

private abbrev hand : P := hdl (Heap ℕ) 3 ()
private abbrev both : P := (emp, hand.2.1, FMap.empty, FMap.single 3 ⟨()⟩)
private abbrev table := stopped.toTbl.thIns 3 ((), .running)
private abbrev liveAgain := stopped.withTbl table

private theorem reuse (n : ℕ) : ∃ U,
    sysC.move (names, stopped, (emp, n)) true (U, liveAgain, (both, n+1)) ∧
    liveAgain.th.val 3 = some ((), .running) ∧ liveAgain.rest = stash ∧
    sysC.Inf (U, liveAgain, (both, n+1)) := by
  have pair : Join hand (runTok (Heap ℕ) 3 ()) both :=
    ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩
  have act : EAct sem stopped.toTbl emp (.fork 3 ()) table both :=
    .fork _ _ (.fork _ _ rfl (join_comm (join_emp hand))) pair
  have fit := V76b54c82.SC.Pool.fej_fork_fitsAt act after (show 3 ∉ stash.2.2.2.dom from Finset.notMem_empty _)
  have disj : Disjoint {3} (stopped.pool.dom ∪ stopped.out.dom) := by
    change Disjoint {3} (({3} : Finset ℕ).erase 3 ∪ ∅)
    simp
  have mark : sysC.move (names, stopped, (emp, n)) true
      (names ∪ ∅ ∪ supp stash.1, liveAgain, (both, n+1)) :=
    .mk after ⟨rfl, rfl, rfl, rfl⟩ (.node act disj) fit (Finset.disjoint_empty_left _)
  exact ⟨_, mark, FMap.val_insert_self .., rfl, counts fit _ _⟩

end
end SSA.LoopConversion.DetachedStopTest

-- In the standard machine a live worker makes a real base choice
-- before stopping. All marks below count genuine named observer moves.
namespace SSA.LoopConversion.DetachedBaseTest

open Designated.SC.Std Pool Nom SepAlg SilentTransfer
open scoped ProdAlg
noncomputable section

private abbrev P := Part ℕ (Heap ℕ) (thr ℕ).Fml
local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private def clock : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Unit where
  Q := ℕ
  part _ := emp
  move n B N l b m := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true ∧ m = n + 1

local instance : MulAction (FinPerm ℕ) clock.Q where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem named (D : Finset ℕ) : clock.Named D where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, succ⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, MvLbl.smul_quiet _, rfl, succ⟩
  known := by rintro _ _ _ _ _ _ ⟨rfl, rfl, _⟩; exact subset_rfl
  made := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, fun π _ => MvLbl.smul_quiet π⟩
  fresh := by rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩; exact Finset.empty_subset _

private abbrev F := (model ℕ).flipS
private abbrev f := (UniformReserve.nothing (A := ℕ) (Γ := [])).at ()
private abbrev D := insert 3 (supp (𝔸 := ℕ) f)
private abbrev code : (thr ℕ).Tr Unit := Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (fun _ => Tree.stopT)
private abbrev solo := Cfg.one Tbl.nil 3 code (emp : P) (some f)
private abbrev sysW := sys (model ℕ).Mt (thr ℕ).sem clock

private theorem safe : (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => Set.univ) (fun _ => (thr ℕ).sem f) D code emp := by
  have hs : Supports (↑D : Set ℕ) code := by
    have eq : Tree.bind (Tree.thrF (Tree.op F.ch)) (fun _ => Tree.stopT) = code := F.thrF_op_bind _
    rw [← eq]
    exact F.supports_thrF_bind (fun π _ _ => Tree.smul_stopT π)
  apply Machine.safeD_baseRev hs
  intro g w j
  refine ⟨by rw [F.step_eq]; exact Option.some_ne_none _, ?_⟩
  rintro B b w' ⟨_, step, mem, hb, _⟩ _
  obtain ⟨rfl, rfl, _⟩ := F.mem_inv step mem hb
  refine ⟨_, j, ?_⟩
  rw [Tree.stopT_eq]
  exact Machine.safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) rfl

private theorem moves (n : ℕ) : sysW.Inf (D, solo, n) ∧
    ∃ U τ, sysW.SReach (D, solo, n) (U, τ, n) ∧ τ.out = solo.out ∧ τ.pool.dom = ∅ ∧ sysW.Inf (U, τ, n) := by
  have st : Start clock D Tbl.nil 3 emp (some f) n :=
    ⟨named D, Finset.mem_insert_self .., Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩,
      by simp [supp_emp], fun _ h => Option.some.inj h ▸ Finset.subset_insert _ _, fun _ _ => rfl⟩
  have fit : Fits (thr ℕ).sem solo emp := ⟨_, fitsAt_one (join_emp _)⟩
  have ok : DetachedWorkers solo := by
    intro a c p h
    have e := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some h)
    subst a
    have atRoot : solo.pool.val 3 = some (code, emp) := FMap.val_single_self ..
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (atRoot.symm.trans h))
    exact ⟨rfl, .base fun _ => .stop⟩
  have inf : sysW.Inf (D, solo, n) := by
    obtain ⟨z, hz⟩ := fit
    refine ⟨fun u => ∃ U, ∃ k : ℕ, u = (U, solo, k), ⟨D, n, rfl⟩, ?_⟩
    rintro _ ⟨U, k, rfl⟩
    have inc : sysW.move (U, solo, k) true (U ∪ ∅ ∪ supp z.1, solo, k+1) :=
      .mk hz ⟨rfl, rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨z, hz⟩ (Finset.disjoint_empty_left _)
    exact ⟨_, _, .refl _, inc, _, _, rfl⟩
  exact ⟨inf, finish_detached ok (st.known safe.supports)
    (good_one_of_safeDRev safe subset_rfl (fun _ => subset_rfl) fit) inf⟩

end
end SSA.LoopConversion.DetachedBaseTest
