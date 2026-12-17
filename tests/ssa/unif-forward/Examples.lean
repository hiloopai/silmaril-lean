module

import Silmaril.SSA.KrishnaswamiUnifForward.Thms
import Silmaril.SSA.KrishnaswamiUnifCounting.Thms
import Silmaril.SSA.StandardLazyBack.Thms
import Silmaril.SSA.LazyReach.Thms
import all tests.ssa.«lazy-back-start».Examples
import all tests.ssa.«unif-forward».History

/-! An independent application of Neel Krishnaswami’s forward entry and
prefix theorems to a real return on his standard SC heap. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Vc314fd3e.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.V2e3b0cdc.SC.Pool.Examples
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev F (_ : E.Q) := False
abbrev lazyEnv := Env.lazyOf M sem E ∅ Rs F
abbrev next (_ : Unit) : Tree (thrSigF ℕ (Std.Fml ℕ) S).R (Val ℕ) := Tree.ret (.num 7)
abbrev realEnv := Env.goOn M sem E F next
abbrev beginRest := LzSt.start S (Val ℕ) (emp : R) old D
abbrev realState : LazyReach.State S realEnv := (D, source, (old.pool, emp, old))
abbrev lazyState : LazyReach.State S lazyEnv := (D, source, Sum.inl beginRest)

private theorem empKnown : Supports (↑D : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π

private theorem oldKnown : Supports (↑D : Set ℕ) old := by
  obtain ⟨s, _, hs, sub, _⟩ := entry.1.libFix
  exact hs.mono (Finset.coe_subset.mpr (sub.trans (by decide)))

private theorem pre : PreStart M sem E ∅ Rs F D source emp old D := by
  have start := Comparison.entry_at_false.mpr entry.1
  have hx : Supports (↑D : Set ℕ) beginRest :=
    LzSt.supports_iff.mpr ⟨(LibSt.supports_iff.mp oldKnown).1, empKnown, oldKnown,
      Finset.empty_subset _, Finset.empty_subset _, by simp [beginRest, LzSt.start], subset_rfl, empKnown⟩
  refine { known := ⟨start.known.env, start.known.pool, fun π h => congrArg Sum.inl (hx π h)⟩
           seen := ⟨subset_rfl, Finset.empty_subset _, oldKnown, empKnown⟩
           libProd := start.libProd
           conf := ⟨D, start.known.pool, Finset.disjoint_empty_right _⟩
           libConf := ⟨D, (LibSt.supports_iff.mp oldKnown).1, empKnown, Finset.disjoint_empty_right _⟩
           outThr := Finset.disjoint_empty_left _
           libThr := start.libThr
           libTok := start.libTok
           libPrivThr := start.libPrivThr
           libOld := start.libOld
           tkFree := Finset.disjoint_empty_right _
           gFree := Finset.disjoint_empty_right _
           oldTok := fun _ _ => Finset.disjoint_empty_right _ }

private theorem knownReal : Known realEnv D source realState.2.2 := by
  have named : E.Named ∅ :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  have pers := Ref.ModelD16.mt_persAct (I := Std.modelD16 ℕ) Std.localActD16 Heap.w1
  have lib : liberal.Named ∅ :=
    SSA.SC.Pool.Env.Named.liberal Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul named (fun _ _ _ h => h)
  have supp : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) next := by
    intro π _ _
    simp [next, Tree.smul_ret, Val.smul_num]
  have real : realEnv.Named ∅ :=
    Env.Named.resume Heap.w1 pers Std.mt_equivariantD16 Std.mt_noInventD16
      (Std.thrD16 ℕ).sem_smul supp subset_rfl lib (fun _ _ _ h => h)
  exact ⟨real.mono (Finset.empty_subset _), pre.known.pool,
    supports_pair (LibSt.supports_iff.mp oldKnown).1 (supports_pair empKnown oldKnown)⟩

private theorem round : RoundPool id source source := by
  refine ⟨?_, fun _ => rfl, rfl, rfl⟩
  intro t
  by_cases h : t = 3
  · subst t
    simp [source, Cfg.one, Tree.ret_bind]
  · simp [source, Cfg.one, h]

/-- Forward entry for a returning thread, with the empty rest and identity result map. -/
theorem forwardEntry :
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ beginRest realState lazyState := by
  exact fwdStartOk E owns ∅ Rs F id next D source source emp old D round rfl pre pre.known
    pre.libConf pre.tkFree pre.gFree ⟨emp, fitsAt_one (join_emp emp)⟩ knownReal

/-- On this concrete entry both readings hold. This does not assume
either of the unproved forward transition laws. -/
theorem historicalEntry :
    SSA.V9a240ab8.SC.Pool.FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩
      beginRest realState lazyState := by
  exact Clients.originalEntry round rfl pre ⟨emp, fitsAt_one (join_emp emp)⟩ knownReal

abbrev withFree : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) (Val ℕ) E.Q := { old with free := {3} }
abbrev startFree := LzSt.start S (Val ℕ) (emp : R) withFree D

/-- The free set can contain the running thread ID at a corrected entry.
Both alternatives of the historical phase rule this out. This separates
the relations on states without claiming reachability from a previous stage. -/
theorem differentPhases :
    FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ startFree
      (D, source, (old.pool, emp, withFree)) (D, source, Sum.inl startFree) ∧
    ¬ SSA.V9a240ab8.SC.Pool.FwdAt M sem E owns ∅ Rs F id next 1 [] ⟨∅⟩ startFree
      (D, source, (old.pool, emp, withFree)) (D, source, Sum.inl startFree) := by
  constructor
  · obtain ⟨pool, prod, env, _, priv⟩ := LibSt.supports_iff.mp oldKnown
    have hs : Supports (↑D : Set ℕ) withFree :=
      LibSt.supports_iff.mpr ⟨pool, prod, env, by decide, priv⟩
    have hx : Supports (↑D : Set ℕ) startFree :=
      LzSt.supports_iff.mpr ⟨pool, empKnown, hs, Finset.empty_subset _, Finset.empty_subset _,
        by simp [startFree, LzSt.start], subset_rfl, empKnown⟩
    refine fwdStartOk E owns ∅ Rs F id next D source source emp withFree D round rfl pre
      ⟨pre.known.env, pre.known.pool, fun π h => congrArg Sum.inl (hx π h)⟩
      ?_ ?_ (Finset.disjoint_empty_left _) ⟨emp, fitsAt_one (join_emp emp)⟩
      ⟨knownReal.env, knownReal.pool, supports_pair pool (supports_pair empKnown hs)⟩
    · refine ⟨∅, ?_, fun π _ => NomSepAlg.smul_emp π, Finset.disjoint_empty_left _⟩
      exact Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
        fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
    · rw [tkn_emp]
      exact Finset.disjoint_empty_left _
  · intro h
    have bad (s : Finset ℕ) (supp : Supports (↑s : Set ℕ) source)
        (avoid : Disjoint s withFree.free) : False := by
      have hit := FMap.dom_subset_of_supports (Cfg.supports_iff.mp supp).2.1
      exact Finset.disjoint_left.mp avoid (hit (show 3 ∈ source.pool.dom by simp [source, Cfg.one]))
        (by decide)
    rcases h.phase with ⟨_, _, _, p⟩ | inv
    · obtain ⟨s, supp, avoid⟩ := p.conf
      exact bad s supp avoid
    · obtain ⟨s, supp, avoid⟩ := inv.conf
      exact bad s supp (avoid.mono_right Finset.subset_union_right)

/-- PreOut allows a result in the current outbox. It compares the running IDs
with the old outbox. Even this valid prefix entry fails global outbox emptiness. -/
theorem prefixReturn :
    LazyReach.Path M sem lazyEnv lazyState lazyState ∧
    ∃ v, (sys M sem lazyEnv).step lazyState v ∧
      PreStart M sem E ∅ Rs F v.1 v.2.1 emp old D ∧ PreOut (E := E) v.2.1 old ∧ v.2.1.out ≠ FMap.empty := by
  have part : lazyEnv.part lazyState.2.2 = emp := by
    change SSA.SC.Pool.markHeld (∅ \ ∅) (SSA.SC.Pool.stripTok ∅ (emp : R)) = emp
    rw [Finset.sdiff_empty, stripTok_empty, markHeld_empty]
  have fit : FitsAt sem source (lazyEnv.part lazyState.2.2) emp := by
    rw [part]
    exact fitsAt_one (join_emp emp)
  have st : Step M sem source (lazyEnv.part lazyState.2.2) 3 ∅ ∅ ((source.dropThr 3).putOut 3 () emp) :=
    Step.ret (by simp [source, Cfg.one])
  have ret := EStep.mk (D := D) fit st (Finset.disjoint_empty_left _)
  refine ⟨⟨rfl, .refl⟩, _, ret, (PreStart.step_of_free Heap.w1 Std.mt_noInventD16 pre
    (Finset.disjoint_empty_right _) ret).2, PreOut.step pre (Finset.disjoint_empty_right _) ret, ?_⟩
  intro e
  have bad := congrArg (fun o => o.val 3) e
  simp [Cfg.putOut] at bad

end
end SSA.Vc314fd3e.SC.Pool.Examples
