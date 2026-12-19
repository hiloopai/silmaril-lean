module

import Silmaril.SSA.LoopConversion.TotalRound.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Forks.Thms
import all tests.ssa.«loop-conversion».Detached

/-! Two different loop trees, two conversion outcomes and attached
workers that can themselves create threads. Independent client of
Neel Krishnaswami's SSA-v2 model, adapting the store and pool
calculations of SingleOutcome, Detached and Stopping.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../docs/ssa/ssa-v2/comparisons/loop-total-round.md). -/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated.Nested

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

private abbrev P := Part ℕ (Heap ℕ) (thr ℕ).Fml
local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private def child : CTm (thr ℕ) [.base .loc] (Comp.all9BA ([.base .loc] : Ctx sigD16)) (.arr .unit) .reg :=
  .fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.detach (.var .z) UniformReserve.child)

private def spawn : Label (A := ℕ) (.prod done key) loc :=
  .lam (.fork UniformReserve.nothing UniformReserve.nothing child
    (.app (.snd .stoup) (.pair (.var (.s .z)) (.var .z))))

private def worker {X : Type} (x : ℕ) : (thr ℕ).Tr X := launch x (fun _ => Tree.stopT)

private def forkAt {X : Type} (x : ℕ) (k : ℕ → (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .fork, (f x, f x)⟩ (Sum.elim k fun _ => worker x)

private theorem childCode (x : ℕ) :
    Tree.bind (child.den ((), x)) (fun _ => Tree.stopT : Unit → Code) = worker x := by
  erw [child, Ref.CTm.den_fork, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · let back : CTm (thr ℕ) [.base .tid, .base .loc]
        (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.arr .unit) .reg := UniformReserve.child
    change Tree.bind ((CTm.detach (.var .z) back).den (((), x), (thr ℕ).tidN.of i)) _ = _
    erw [Ref.CTm.den_detach, Tree.bind_node]
    have e : back.den (((), x), (thr ℕ).tidN.of i) = Tree.ret () := by rfl'
    erw [e, Tree.ret_bind]
    rfl'
  change Tree.bind (Tree.bind (Tree.ret ()) _) _ = _
  rw [Tree.ret_bind, Tree.stopT_bind]
  rfl

private theorem code (x : ℕ) : spawn.den () x = forkAt x (fun i => Tree.ret (.inr (x, i))) := by
  let back : CTm (thr ℕ) [.base .tid, .base .loc]
      (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.prod done key) .reg :=
    .app (.snd .stoup) (.pair (.var (.s .z)) (.var .z))
  change (CTm.fork UniformReserve.nothing UniformReserve.nothing child back).den ((), x) = _
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · rfl'
  exact childCode x

private theorem worker_bind {X : Type} (x : ℕ) (k : Result → (thr ℕ).Tr X) :
    Tree.bind (worker x) k = worker x := by
  erw [worker, launch, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change Tree.bind (release i Tree.stopT) k = _
    erw [release, Tree.bind_node]
    exact congrArg _ (funext fun _ => Tree.stopT_bind k)
  exact Tree.stopT_bind k

private theorem safeStop (x : ℕ) (D : Finset ℕ) :
    (model ℕ).Mt.SafeDTotRev True (thr ℕ).sem (thr ℕ).lvl (fun _ _ => ∅)
      (stopPost True (thr ℕ).sem (f x)) D (Tree.stopT : Code) emp ((thr ℕ).lvl (f x)) ∅ := by
  rw [Tree.stopT_eq]
  exact safeDTot_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) ⟨rfl, fun _ => rfl⟩

private theorem safeWorker (x : ℕ) (D : Finset ℕ) (hs : Supports (↑D : Set ℕ) (worker x : Code)) :
    (model ℕ).Mt.SafeDTotRev True (thr ℕ).sem (thr ℕ).lvl (fun _ _ => ∅)
      (stopPost True (thr ℕ).sem (f x)) D (worker x : Code) emp ((thr ℕ).lvl (f x)) ∅ := by
  rw [worker, launch] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeDTot_forkRev hs (thr_precise _) unit (join_emp _) (fun _ => noHeld_emp)
  intro i _
  refine ⟨safeStop x _, fun pp j => ?_⟩
  have wh : Supports (↑(insert i D) : Set ℕ) (release i (Tree.stopT : Code)) := by
    have h := Tree.supports_node_sub hs (Sum.inl i)
    erw [supp_inl, Nom.supp_name] at h
    simpa using h
  exact safeDTot_detachRev wh j (fun _ e => e) (safeStop x _)

private theorem spawnTotal : CValidLabT (.prod output J) spawn K := by
  rintro ⟨⟩ x p mem D hx _ m O _
  have hs := ((spawn.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [code, forkAt] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeDTot_forkRev hs (thr_precise _) unit (join_comm (join_emp _)) (fun _ => noHeld_emp)
  intro i _
  constructor
  · have h := Tree.supports_node_sub hs (Sum.inr PUnit.unit)
    apply safeWorker
    exact h.mono (Finset.coe_subset.mpr
      (Finset.union_subset (Finset.subset_insert ..) (supp_subset (fun _ _ => rfl))))
  intro pp j
  have wh := Tree.supports_node_sub hs (Sum.inl i)
  erw [supp_inl, Nom.supp_name] at wh
  have same : pp.1 = p.1.1 := join_func j.1 (join_emp _)
  refine safeDTot_retRev (by simpa using wh) ⟨?_, fun _ => rfl⟩
  change x ∈ pp.1.dom
  exact same.symm ▸ Heap.mem_dom_of_eq_some mem

private abbrev after := MultipleExample.target
private abbrev toss := MultipleExample.change
private abbrev mid : Label (A := ℕ) (.prod done key) MultipleExample.tagged :=
  .pair spawn Detached.stopNow
private abbrev src := mid.slet toss
private abbrev step0 := (Labels.edge (k := done) toss).slet spawn
private abbrev dst : Label (A := ℕ) (.prod done MultipleExample.tagged) MultipleExample.tagged :=
  .pair (step0.slet ((put 2).ssubst (put 0))) Detached.stopNow

private theorem exitTotal {m : sigD16.LTy} (M : LTyR (thr ℕ).parts [] m) :
    CValidLabT (.prod output M) Detached.stopNow (holds 1) := by
  intro γ x p _ D hx _ n O _
  exact safeDTot_retRev (((Detached.stopNow (m := m)).funSupports_den γ).apply x |>.mono (Finset.coe_subset.mpr hx))
    ⟨trivial, fun _ => rfl⟩

private theorem totalSrc : CValidLabT (.prod output J) src J := by
  have both : (scTot (thr ℕ)).ValidLab (.prod output J) spawn K := spawnTotal
  exact SafeRel.ValidLab.slet (scTot_seq equivariantD16 Heap.w1) (both.pair (exitTotal J)) MultipleExample.ok

private theorem totalDst : CValidLabT (.prod output after) dst after := by
  have act : (scTot (thr ℕ)).Seq := scTot_seq (T := thr ℕ) equivariantD16 Heap.w1
  have same : (scTot (thr ℕ)).ValidLab (ξ := Comp.all9BA []) (.prod output after) .stoup (.prod output after) :=
    SafeRel.ValidLab.stoup (R := scTot (thr ℕ)) scTot_ret _
  have edge : CValidLabT (.prod output after) (Labels.edge toss) (.prod output J) := by
    apply same.fst.pair
    intro γ x p mem D hx hp
    rw [← CTm.den_slet_beta]
    exact SafeRel.ValidLab.slet act same.snd MultipleExample.ok γ x p mem D hx hp
  have reset : CValidLabT K ((put 2).ssubst (put 0)) K := by
    intro γ x p mem D hx hp
    rw [← CTm.den_slet_beta]
    exact SafeRel.ValidLab.slet act (put_total 2 0) (put_total 0 2) γ x p mem D hx hp
  exact (SafeRel.ValidLab.slet act (SafeRel.ValidLab.slet act edge spawnTotal) reset).pair (exitTotal after)

private theorem equalDst : CEqLab E (.prod output after) ((Labels.edge toss).slet mid) dst after := by
  rintro ⟨⟩ (x | x) p mem D hx hp
  · have h := (Detached.edge_ok MultipleExample.ok.forget).slet
      (CEqLab.refl equivariantD16 Heap.w1 spawnTotal.forget)
    have both := (h.slet (undo 0 2).symm) () x p mem D (by simpa [supp_inl] using hx) hp
    rw [CTm.den_stoup_slet] at both
    exact both
  change RelAt E _ _ _ (Tree.bind (Tree.ret (.inl () : Result)) _) _ _
  rw [Tree.ret_bind]
  exact (CEqLab.refl (E := E) equivariantD16 Heap.w1 (Detached.exit_ok after))
    () x p mem D (by simpa [supp_inr] using hx) hp

private theorem square : UniformDer.Square E output J after src dst toss := by
  intro γ x p mem D hx hp
  have h := (equalDst.slet (CEqLab.refl equivariantD16 Heap.w1 MultipleExample.ok.forget)) γ x p mem D hx hp
  change RelAt E _ _ _ ((src.ssubst (Labels.edge toss)).den γ x) ((toss.ssubst dst).den γ x) _
  rw [← CTm.den_slet_beta, ← CTm.den_slet_beta, CTm.den_slet_assoc (Labels.edge toss) mid toss]
  exact h

private abbrev original := CTm.fix .stoup src
private abbrev converted := toss.ssubst (.fix .stoup dst)
private theorem ends : Terminates J toss := terminates_of_total MultipleExample.priv MultipleExample.ok
private theorem quiet : Labels.SilentAt done J toss :=
  SilentTransfer.silent MultipleExample.ok.forget MultipleExample.priv ends
private theorem lo : Labels.Ordered J (src.ssubst (Labels.edge toss)) (toss.ssubst dst) :=
  fun γ x p m D g r => (square γ x p m D g r).2.2.1
private theorem hi : Labels.Ordered J (toss.ssubst dst) (src.ssubst (Labels.edge toss)) :=
  fun γ x p m D g r => (square γ x p m D g r).2.2.2

private theorem backwardTarget : Labels.Ordered J original converted :=
  TotalRound.backward_of_total_target (idEq output).left totalSrc.forget MultipleExample.ok.forget ends
    lo MultipleExample.priv.1 quiet totalDst

private theorem backwardSource : Labels.Ordered J original converted :=
  TotalRound.backward_of_total_source (idEq output).left totalDst.forget MultipleExample.ok.forget ends
    lo MultipleExample.priv.1 quiet hi totalSrc

private theorem fromSource : CEqLab E output original converted J :=
  TotalRound.simulation_of_total_source (idEq output).left totalDst.forget MultipleExample.ok.forget
    MultipleExample.priv ends square totalSrc

private theorem fromTarget : CEqLab E output original converted J :=
  TotalRound.simulation_of_total_target (idEq output).left totalSrc.forget MultipleExample.ok.forget
    MultipleExample.priv ends square totalDst

private theorem ra : RAOpenRuns.Equation native (thr ℕ).sem (Label.ty output J) ∅
    (Label.fill original) (Label.fill converted) :=
  let q : CEqLabRuns (poolEqRuns ℕ) output original converted J := PoolRelRuns.Lab.of_poolR fromSource
  RAOpenRuns.equation native (Label.valid_iff.mpr q.left) (Label.valid_iff.mpr q.right)
    (StandardClosedRuns.labelEquiv q)

private abbrev F := (model ℕ).flipS

private def turn {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) (r : (model ℕ).sig.R F.ch) :=
  Tree.bind (F.pick ((MultipleExample.branch false).den () (0, i))
    ((MultipleExample.branch true).den () (0, i)) r) (fun v => Tree.bind (mid.den () v) k)

private theorem beginRound {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) :
    Tree.bind (src.den () (0, i)) k = Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (turn i k) := by
  change Tree.bind (Tree.bind (toss.den () (0, i)) _) _ = _
  rw [toss, MultipleExample.change, Labels.choose_den, Tree.bind_assoc, Tree.bind_assoc, F.thrF_op_bind]
  rfl

private theorem again {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) :
    turn i k F.l = writeThen (forkAt 0 (fun a => k (.inr (0, a)))) := by
  erw [turn, F.pick_l, Detached.branchCode, Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  rw [Tree.ret_bind]
  change Tree.bind (spawn.den () 0) k = _
  erw [code, forkAt, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | _)
  · exact Tree.ret_bind _ _
  exact worker_bind 0 k

private abbrev owned (p : P) (a : ℕ) : P := (p.1, p.2.1.insert a ⟨f 0⟩, p.2.2)
private abbrev add {X : Type} (σ : State X) (c : (thr ℕ).Tr X) (i a : ℕ) (k : (thr ℕ).Tr X) (p : P) :=
  ((((σ.setThr a c emp).withTbl (σ.toTbl.thIns a (f 0, .running))).setThr i k (owned p a)).setTok a (f 0))

private theorem forkStep {X : Type} [Nominal ℕ X] (D : Finset ℕ) {i : ℕ} {c : (thr ℕ).Tr X} {σ : State X}
    {k : ℕ → (thr ℕ).Tr X} {p : P} (fit : Fits (thr ℕ).sem σ emp)
    (ht : σ.pool.val i =
      some ((Tree.node ⟨.inr .fork, (f 0, f 0)⟩ (Sum.elim k fun _ => c) : (thr ℕ).Tr X), p)) :
    ∃ U a, a ∉ σ.pool.dom ∧ a ∉ p.2.1.dom ∧
      (system X).step (D, σ, .unit) (U, add σ c i a (k a) p, .unit) ∧
      Fits (thr ℕ).sem (add σ c i a (k a) p) emp := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at fresh
  obtain ⟨⟨⟨⟨⟨hk, hp⟩, ho⟩, he⟩, hr⟩, hand⟩ := fresh
  have apart : Disjoint {a} (D ∪ supp z.1) := by simp [hk.1, hk.2]
  have fork : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp i {a} {a} (add σ c i a (k a) p) :=
    .fork ht (thr_precise _) rfl (join_comm (join_emp _)) hp ho
      (.fork a _ (FMap.val_eq_none he) (join_hdl_of_not_mem (f 0) hand)) hz.prod hr
  exact ⟨_, a, hp, hand, .mk hz fork apart, fork.fits ⟨_, hz⟩⟩

private theorem flipWrite {X : Type} [Nominal ℕ X] (D : Finset ℕ) {σ : State X} {i : ℕ} {p : P}
    {k : Result → (thr ℕ).Tr X} (fit : Fits (thr ℕ).sem σ emp) (heap : p.1 = memory.1)
    (here : σ.pool.val 3 = some (Tree.bind (src.den () (0, i)) k, p)) :
    let ρ := (σ.setThr 3 (turn i k F.l) p).setThr 3 (forkAt 0 (fun a => k (.inr (0, a)))) p
    ∃ U, (system X).SReach (D, σ, .unit) (U, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp := by
  rw [beginRound] at here
  obtain ⟨z, fit⟩ := fit
  obtain ⟨_, rest, j⟩ := Cfg.take_thr fit.prod here
  have act : (model ℕ).Mt.ActStep F.ch z.1 ∅ F.l z.1 :=
    ⟨_, F.step_eq _, .inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  let mid := σ.setThr 3 (turn i k F.l) p
  have flip : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 ∅ (supp z.1 ∪ supp (F.l, z.1)) mid :=
    .base here rest j act j.1
  let next := forkAt 0 (fun a => k (.inr (0, a)))
  have hit : mid.pool.val 3 = some (writeThen next, p) := by rw [← again i k]; exact FMap.val_insert_self ..
  obtain ⟨v, fv⟩ := flip.fits ⟨_, fit⟩
  obtain ⟨_, frame, merge⟩ := Cfg.take_thr fv.prod hit
  have own : (model ℕ).Mt.LOut (.inl SEOpD16.write) (0, .num 0) p.1 ∅ PUnit.unit p.1 := heap.symm ▸ writeOut
  obtain ⟨w, jw, st⟩ :=
    LOut.move Heap.w1 (Store.write_stable 0 (.num 0)).1 own merge.1 (Finset.disjoint_empty_left _)
  have write : Pool.Step (model ℕ).Mt (thr ℕ).sem mid emp 3 ∅ (supp v.1 ∪ supp (PUnit.unit, w))
      (mid.setThr 3 next p) := .base hit frame merge st jw
  exact ⟨_, (Relation.ReflTransGen.single (r := (system X).step)
    (EStep.mk (D := D) (q := .unit) (part := (still X).part) fit flip (Finset.disjoint_empty_left _))).tail
    (.mk fv write (Finset.disjoint_empty_left _)), write.fits ⟨_, fv⟩⟩

private abbrev batchCode (n i : ℕ) := Tree.rounds (src.den ()) n (0, i)

-- The root can post a right return at every positive length. Keep the
-- worker code, handle and table entry of the last actual fork.
private theorem feedback (n : ℕ) (D : Finset ℕ) {σ : Config} {p : P} {i : ℕ}
    (fit : Fits (thr ℕ).sem σ emp) (heap : p.1 = memory.1)
    (ht : σ.pool.val 3 = some (batchCode (n + 1) i, p)) :
    ∃ V ρ a w, run.SReach (D, σ, .unit) (V, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp ∧
      ρ.out.val 3 = some (.inr (0, a), w) ∧ ρ.pool.val a = some (worker 0, emp) ∧
      ρ.th.val a = some (f 0, .running) ∧ a ∈ w.2.1.dom := by
  induction n generalizing i D σ p with
  | zero =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, first, fitting⟩ := flipWrite D fit heap ht
    obtain ⟨V, a, ha, _, fork, ⟨_, ft⟩⟩ := forkStep U fitting (FMap.val_insert_self ..)
    have ne : a ≠ 3 := by
      intro eq
      exact ha (eq.symm ▸ Finset.mem_insert_self ..)
    let k := fun b : ℕ => (Tree.ret (.inr (0, b)) : Code)
    let after : Result → Code := Sum.elim (fun y => Tree.ret (.inl y)) (Tree.rounds (src.den ()) 0)
    let τ := add ((σ.setThr 3 (turn i after F.l) p).setThr 3 (forkAt 0 k) p) (worker 0) 3 a (k a) p
    let ρ := (τ.dropThr 3).putOut 3 (.inr (0, a)) (owned p a)
    have post : Pool.Step (model ℕ).Mt (thr ℕ).sem τ emp 3 ∅ ∅ ρ :=
      .ret (show τ.pool.val 3 = some (k a, owned p a) from FMap.val_insert_self ..)
    refine ⟨_, ρ, a, _, (first.tail fork).tail (.mk ft post (Finset.disjoint_empty_left _)),
      post.fits ⟨_, ft⟩, FMap.val_insert_self .., ?_, FMap.val_insert_self .., Finset.mem_insert_self ..⟩
    exact (FMap.val_erase_of_ne _ ne).trans ((FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..))
  | succ n ih =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, first, fitting⟩ := flipWrite D fit heap ht
    obtain ⟨V, a, _, _, fork, ft⟩ := forkStep U fitting (FMap.val_insert_self ..)
    obtain ⟨W, ρ, b, w, tail, hit⟩ := ih V (i := a) (p := owned p a) ft heap (FMap.val_insert_self ..)
    exact ⟨W, ρ, b, w, (first.tail fork).trans tail, hit⟩

private theorem notBase : ¬ BaseToStop (worker 0 : Code) := by
  intro h
  generalize eq : (worker 0 : Code) = b at h
  cases h with
  | stop =>
    rw [Tree.stopT_eq] at eq
    have bad := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases bad
  | base _ => exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj eq))

private theorem live (n : ℕ) :
    ∃ V ρ a w, run.SReach (names 1, Detached.init (batchCode (n + 1) 1), .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (0, a), w) ∧ ρ.th.val a = some (f 0, .running) ∧ a ∈ w.2.1.dom ∧
      ¬ StoppingWorkers ρ ∧ ∃ U μ b, run.step (V, ρ, .unit) (U, μ, .unit) ∧ b ∉ ρ.pool.dom ∧
        μ.pool.val b = some (Tree.stopT, emp) ∧ μ.pool.val a = some (release b Tree.stopT, owned emp b) := by
  obtain ⟨V, ρ, a, w, steps, fit, out, child, th, own⟩ := feedback n (names 1)
    (σ := Detached.init (batchCode (n + 1) 1)) ⟨_, fitsAt_one (join_emp _)⟩ rfl (FMap.val_single_self ..)
  obtain ⟨U, b, free, _, step, _⟩ := forkStep V fit child
  have ne : b ≠ a := fun e => free (e.symm ▸ FMap.mem_dom_of_eq_some child)
  refine ⟨V, ρ, a, w, steps, out, th, own, fun h => notBase (h _ _ _ child), U, _, b, step, free, ?_, FMap.val_insert_self ..⟩
  exact (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..)

private theorem failsStopping :
    ¬ StoppingBatches (supp (𝔸 := ℕ) (() : (model ℕ).env [])) (postD J () Obs.none) (src.den ()) := by
  intro h
  obtain ⟨m, pos, stop⟩ := h watch _ _ _ _ _ _ _ (input 1) (admitted 1) (start 1) ⟨_, fitsAt_one (join_emp _)⟩ 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨_, _, _, _, steps, out, _, _, no, _⟩ := live n
  exact no (stop _ _ _ _ _ steps.reach out)

private abbrev spinning (i : ℕ) := Tree.dagger (src.den ()) (0, i)

private theorem treesDiffer : original.den () (0, 1) ≠ converted.den () (0, 1) := by
  intro eq
  have os : original.den () (0, 1) = spinning 1 := Tree.bind_ret _
  rw [os, spinning, Tree.dagger_fix, beginRound, converted, CTm.den_ssubst_lab] at eq
  rw [toss, MultipleExample.change, Labels.choose_den, Tree.bind_assoc, F.thrF_op_bind] at eq
  have h := congrFun (Tree.node_inj eq) F.l
  rw [again] at h
  dsimp only at h
  erw [F.pick_l, Detached.branchCode, Tree.bind_node] at h
  have e := congrFun (Tree.node_inj h) PUnit.unit
  erw [Tree.ret_bind] at e
  change forkAt 0 _ = Tree.bind (Tree.dagger (dst.den ()) (.inl 0)) Tree.ret at e
  rw [Tree.bind_ret, Tree.dagger_fix] at e
  change forkAt 0 _ = Tree.bind (Tree.bind (((put 2).ssubst (put 0)).den () 0) (step0.den ())) _ at e
  rw [CTm.den_ssubst_lab, Tree.bind_assoc, Tree.bind_assoc, putNext] at e
  exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj e))

private theorem beyondStopping :
    ¬ Labels.Single J toss ∧ original.den () (0, 1) ≠ converted.den () (0, 1) ∧
      ¬ StoppingBatches (supp (𝔸 := ℕ) (() : (model ℕ).env [])) (postD J () Obs.none) (src.den ()) ∧
      CEqLab E output original converted J :=
  ⟨MultipleExample.notSingle, treesDiffer, failsStopping, fromTarget⟩

private theorem twoOutcomes (b : Bool) :
    (memory, Obs.none) ∈ J.at () (0, 1) ∧
      (model ℕ).Mt.Exits (Labels.base toss () (0, 1)) memory.1 ∅
        (MultipleExample.result b 0) (Heap.single 0 (.num b.toNat)) :=
  ⟨admittedHere 1, Detached.alternatives b 1⟩

end
end SSA.Designated.SC.Std.PrivateStore.Repeated.Nested
