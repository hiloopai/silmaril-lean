module

import Silmaril.SSA.LazyReach.Thms
import Silmaril.SSA.StandardLazyBack.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs
import all tests.ssa.«lazy-back-start».Examples
import all tests.ssa.«unif-counting».Examples

/-! Independent finite run on Neel Krishnaswami's standard SC machine.
The source creates a lock and reaches bottom. The rest has a returning
thread and an unused stand-in. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Pool.LazyReach.Examples

open Nom SepAlg
open SSA.V710257e1.SC.Pool
open SSA.V2e3b0cdc.SC.Pool.Examples
open SSA.V710257e1.SC.Pool.Examples (fz)
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev F (_ : E.Q) := False
abbrev src := Env.lazyOf M sem E ∅ Rs F
abbrev tgt := SSA.SC.Pool.Env.liberal M sem E F
abbrev Q : Std.Fml ℕ := ⟨.emp, 0⟩
abbrev prog : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit := newlockN Q fun _ => ⊥
abbrev initial := Cfg.one Tbl.nil 3 prog (emp : R) none
abbrev table := (Tbl.nil : Tbl ℕ (Heap ℕ) (Std.Fml ℕ)).lkIns 4 (Q, .free emp)
abbrev key := cell (Heap ℕ) 4 (LCell.full false Q)
abbrev created : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Unit := Cfg.one table 3 ⊥ key none
abbrev first : State S src := (D, initial, Sum.inl x)
abbrev last : State S src := (D ∪ {4}, created, Sum.inl x)

private theorem model : BackHyp M sem E fz owns ∅ := by
  have named : E.Named ∅ :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  exact StandardLazyBack.backHyp named (fun π _ => (Val.smul_num π 7).symm)

private theorem fit : FitsAt sem initial x.shown emp := by
  have shown : x.shown = emp := by
    simp [LzSt.shown, rest, Cfg.one, Tbl.nil, SC.Pool.markHeld_empty, SC.Pool.stripTok_empty]
  rw [shown]
  exact fitsAt_one (join_emp emp)

private theorem support : Supports (↑({3} : Finset ℕ) : Set ℕ) initial := by
  have part : Supports (↑({3} : Finset ℕ) : Set ℕ) (emp : R) := fun π _ => NomSepAlg.smul_emp π
  refine Cfg.supports_iff.mpr ⟨Tbl.supports_nil, FMap.supports_single (by simp)
    (supports_pair ?_ part), FMap.supports_empty, part, FMap.supports_empty⟩
  intro π _
  let a : (thrSigF ℕ (Std.Fml ℕ) S).Act := ⟨.inr .newlock, Q⟩
  exact (Tree.smul_node_fixed π (a := a) rfl (fun _ => ⊥)).trans
    (congrArg (Tree.node a) (funext fun _ => Tree.smul_bot π))

private theorem start : BackStart M sem E owns ∅ Rs F D initial x := by
  have h := Comparison.entry_at_false.mpr entry.1
  exact { h with
    known := ⟨h.known.env, support.mono (by simp [D]), h.known.state⟩
    fit := ⟨emp, fit⟩
    conf := ⟨{3}, support, by decide⟩
    oldTok := fun _ _ => Finset.disjoint_empty_right _ }

private theorem create : (sys M sem src).step first last := by
  have act : TAct sem Tbl.nil (emp : R) (.newlock 4 Q emp) table key :=
    TAct.newlock 4 Q emp (Std.thr_preciseD16 Q) rfl (Std.Body.mem_sem_emp.mpr rfl)
      (join_emp emp) (join_comm (join_emp key))
  have step : Step M sem initial x.shown 3 {4} {4} created := by
    have h := Step.newlock (M := M) (g := x.shown) (σ := initial)
      (FMap.val_single_self 3 _) act
    unfold initial Cfg.one at h
    rw [one_setThr] at h
    exact h
  have empty : supp (𝔸 := ℕ) (emp : R).1 = ∅ := NomSepAlg.supp_emp
  have fresh : Disjoint ({4} : Finset ℕ) (D ∪ supp (emp : R).1) := by rw [empty]; decide
  have h := EStep.mk (part := src.part) (q := Sum.inl x) fit step fresh
  rw [empty, Finset.union_empty] at h
  exact h

private theorem onlyThread {i : ℕ} {tr p} (h : initial.pool.val i = some (tr, p)) : prog = tr := by
  have hi := FMap.mem_dom_of_eq_some h
  have : i = 3 := by simpa [initial, Cfg.one] using hi
  subst i
  exact congrArg Prod.fst (Option.some.inj ((FMap.val_single_self 3 _).symm.trans h))

private theorem safe : SafeActs M initial := by
  intro i k v κ p h
  have bad := congrArg ActSig.Act.kind (Tree.node_act_inj (onlyThread h))
  cases bad

private theorem path : Path M sem src first last :=
  ⟨rfl, .single ⟨.inl create, safe, rfl⟩⟩

private theorem bottom : created.pool.val 3 = some (⊥, key) :=
  FMap.val_single_self 3 _

private theorem before {t : State S tgt} {bs : List (ℕ × ℕ)}
    (rel : Related M sem E ∅ Rs F fz bs ⟨∅⟩ first t) : ¬ t.2.2.pool.AtBot := by
  obtain ⟨_, _, _, _, _, lib, _⟩ := rel
  rintro ⟨i, p, h⟩
  rw [lib.pool] at h
  change (initial.pool.val i).map _ = some (⊥, p) at h
  by_cases hi : i = 3
  · subst i
    have e : Tree.bind prog (fun z => Tree.ret (fz z)) = ⊥ := by
      simpa [initial, Cfg.one] using congrArg (Option.map Prod.fst) h
    let a : (thrSigF ℕ (Std.Fml ℕ) S).Act := ⟨.inr .newlock, Q⟩
    exact Tree.bot_ne_node _ _ (e.symm.trans (Tree.bind_node a _ _))
  · simp [initial, Cfg.one, hi] at h

private theorem outside {t : State S tgt} {gh : BkGh ℕ}
    (rel : Related M sem E ∅ Rs F fz [] gh last t) : ¬ (sys M sem tgt).bot t := by
  obtain ⟨pre, eq, _, peer, _⟩ := rel
  have he : pre = [] := (List.append_eq_nil_iff.mp eq.symm).1
  subst pre
  have hp : t.2.1.pool = rest.pool := by
    have same : t.2.1.pool = ((1 : FinPerm ℕ) • rest).pool := peer.pool
    simpa using same
  rintro ⟨i, p, h⟩
  rw [hp] at h
  have hi : i = 0 := by simpa [rest, Cfg.one] using FMap.mem_dom_of_eq_some h
  subst i
  exact Tree.bot_ne_ret _ (congrArg Prod.fst (Option.some.inj (h.symm.trans (FMap.val_single_self 0 _))))

/-- With no marked base state, the first bottom thread appears after allocating a fresh lock.
The target changes state, yet its system's bottom predicate still fails at the endpoint. -/
theorem freshLock : ¬ initial.AtBot ∧ (sys M sem src).step first last ∧
    ∃ t t' : State S tgt, Related M sem E ∅ Rs F fz [] ⟨∅⟩ first t ∧
      Known tgt t.1 t.2.1 t.2.2 ∧ ¬ t.2.2.pool.AtBot ∧
      (sys M sem tgt).Reach t t' ∧ t'.2.2.pool.AtBot ∧ ¬ (sys M sem tgt).bot t' := by
  obtain ⟨_, τ, o, rel, kn, _, _, t', run, related, hit⟩ :=
    back_reach_start model (fun _ _ _ h => h) start path rfl ⟨3, key, bottom⟩
  refine ⟨?_, create, (_, τ, o), t', rel, kn, before rel, run, hit, outside related⟩
  rintro ⟨i, p, h⟩
  exact Tree.bot_ne_node _ _ (onlyThread h).symm

/-- An unused prediction is allowed. Thread 3 keeps the key to lock 4. -/
theorem predictedLock :
    ∃ t t' : State S tgt, Related M sem E ∅ Rs F fz [(1, 2)] ⟨∅⟩ first t ∧
      2 ∈ t.2.2.free ∧ ¬ t.2.2.pool.AtBot ∧ (sys M sem tgt).Reach t t' ∧
      t'.2.2.pool.pool.val 3 = some (⊥, key) := by
  obtain ⟨_, iv, lift⟩ := simulate model path start.known (start.inv model) rfl
  obtain ⟨pr, run⟩ := lift [(1, 2)] separateLists.2.1
  obtain ⟨τ, o, rel, _, free⟩ := start.target model (fun _ _ _ h => h) path.1 pr
  obtain ⟨t', steps, related⟩ := run (_, τ, o) rel
  refine ⟨(_, τ, o), t', rel, ?_, before rel, steps, bot_slot iv related bottom⟩
  change 2 ∈ o.free
  simp [free, D]

open SSA.V710257e1.SC.Pool.Examples (observer outboxAfterReturn exceptionalMiddle marked)

/-- This genuine return precludes every empty-outbox path to its endpoint. -/
theorem returnRejected :
    ∃ v, (sys M sem observer).step (D, source, Sum.inl x) v ∧
      ¬ Path M sem observer (D, source, Sum.inl x) v := by
  obtain ⟨_, v, st, ne⟩ := outboxAfterReturn
  exact ⟨v, st, fun p => ne (Path.out p)⟩

/-- From the mismatched middle state, even finite reach cannot restore token agreement. -/
theorem mismatchPersists :
    ∃ u : State S observer, ∀ v, (sys M sem observer).Reach u v →
      ¬ ShownAt M sem E ∅ Rs marked v.2.2 := by
  obtain ⟨g, _, ne⟩ := exceptionalMiddle
  exact ⟨(D, source, Sum.inr (x, g)), fun _ r h => ne (shown_of_reach r h)⟩

end
end SSA.Pool.LazyReach.Examples
