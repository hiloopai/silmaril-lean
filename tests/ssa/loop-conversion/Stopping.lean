module

import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Forks.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.RA.Thms
import all tests.ssa.«loop-conversion».Detached

/-! A multi-outcome loop on Neel Krishnaswami's standard SC heap.
Each backedge adds one attached peer and one detached peer.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../docs/ssa/ssa-v2/comparisons/loop-stopping.md). -/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated.Stopping

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

private abbrev P := Part ℕ (Heap ℕ) (thr ℕ).Fml
local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private def hold : Label (A := ℕ) loc loc :=
  .lam (.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.app .stoup (.var (.s .z))))

private def forkAt {X : Type} (x : ℕ) (k : ℕ → (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .fork, (f x, f x)⟩ (Sum.elim k fun _ => Tree.stopT)

private theorem holdCode (x : ℕ) : hold.den () x = forkAt x (fun _ => Tree.ret x) := by
  let back : CTm (thr ℕ) [.base .tid, .base .loc]
      (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) loc .reg := .app .stoup (.var (.s .z))
  change (CTm.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child back).den ((), x) = _
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · rfl'
  exact Tree.ret_bind _ _

private theorem holdValid : CValidLab K hold K := by
  rintro ⟨⟩ x p mem D hx _
  have hs := ((hold.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [holdCode, forkAt] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeD_forkRev hs (thr_precise _) unit (join_comm (join_emp _))
  intro i _
  constructor
  · change (model ℕ).Mt.SafeDRev _ _ _ _ (Tree.stopT : (thr ℕ).Tr ℕ) _
    rw [Tree.stopT_eq]
    exact safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) unit
  intro pp j
  have wh := Tree.supports_node_sub hs (Sum.inl i)
  erw [supp_inl, Nom.supp_name] at wh
  have same : pp.1 = p.1.1 := join_func j.1 (join_emp _)
  refine safeD_retRev (by simpa using wh) ⟨∅, ?_⟩
  change pp.1.val x = _
  rw [same]
  exact mem

private abbrev after := MultipleExample.target
private abbrev toss := MultipleExample.change
private abbrev mid : Label (A := ℕ) (.prod done key) MultipleExample.tagged :=
  .pair (.slet spawn hold) Detached.stopNow
private abbrev src := mid.slet toss
private abbrev step0 := Detached.step0.slet hold
private abbrev dst : Label (A := ℕ) (.prod done MultipleExample.tagged) MultipleExample.tagged :=
  .pair (step0.slet ((put 2).ssubst (put 0))) Detached.stopNow

private theorem midValid : CValidLab (.prod output J) mid after :=
  (((CEqLab.refl (E := E) equivariantD16 Heap.w1 vs).slet
    (CEqLab.refl equivariantD16 Heap.w1 holdValid)).pair
    (CEqLab.refl equivariantD16 Heap.w1 (Detached.exit_ok J))).left

private theorem restore {O : LTyR (thr ℕ).parts [] done} (v : CValidLab (.prod O J) spawn K) :
    CEqLab E (.prod O after) step0 (step0.slet ((put 2).ssubst (put 0))) K := by
  have h := ((Detached.edge_ok MultipleExample.ok.forget).slet (CEqLab.refl equivariantD16 Heap.w1 v)).slet
    (CEqLab.refl equivariantD16 Heap.w1 holdValid)
  intro γ x p mem D hx hp
  have both := (h.slet (undo 0 2).symm) γ x p mem D hx hp
  rw [CTm.den_stoup_slet] at both
  exact both

private theorem equalDst : CEqLab E (.prod output after) ((Labels.edge toss).slet mid) dst after := by
  rintro ⟨⟩ (v | v) p mem D hx hp
  · change RelAt E _ _ _ (Tree.bind (Tree.bind (hold.den () v) (spawn.den ())) _) _ _
    rw [Tree.bind_assoc]
    exact (restore vs) () v p mem D (by simpa [supp_inl] using hx) hp
  change RelAt E _ _ _ (Tree.bind (Tree.ret (.inl () : Result)) _) _ _
  rw [Tree.ret_bind]
  exact (CEqLab.refl (E := E) equivariantD16 Heap.w1 (Detached.exit_ok after))
    () v p mem D (by simpa [supp_inr] using hx) hp

private theorem typed : CValidLab (.prod output J) src J :=
  ((CEqLab.refl (E := E) equivariantD16 Heap.w1 midValid).slet
    (CEqLab.refl equivariantD16 Heap.w1 MultipleExample.ok.forget)).left

private theorem aggregate : UniformDer.Square E output J after src dst toss := by
  intro γ x p mem D hx hp
  have h := (equalDst.slet (CEqLab.refl equivariantD16 Heap.w1 MultipleExample.ok.forget)) γ x p mem D hx hp
  change RelAt E _ _ _ ((src.ssubst (Labels.edge toss)).den γ x) ((toss.ssubst dst).den γ x) _
  rw [← CTm.den_slet_beta, ← CTm.den_slet_beta, CTm.den_slet_assoc (Labels.edge toss) mid toss]
  exact h

private abbrev F := (model ℕ).flipS

private theorem pattern (v : ℕ × ℕ) : StoppingForks (src.den () v) := by
  have flip : StoppingForks (toss.den () v) := by
    rw [toss, MultipleExample.change, Labels.choose_den, F.thrF_op_bind]
    apply StoppingForks.node Sum.inl_ne_inr
    intro b
    unfold Machine.Sched.pick
    split <;> rw [Detached.branchCode] <;> exact .node Sum.inl_ne_inr (fun _ => .ret _)
  refine flip.bind ?_
  rintro (x | _)
  · have first : StoppingForks (hold.den () x) := by
      rw [holdCode]
      exact .fork .stop (fun _ => .ret _)
    apply first.bind
    intro y
    rw [den]
    exact .fork .stop (fun _ => .node (by intro h; cases h) (fun _ => .ret _))
  exact .ret _

private theorem workers : ∀ γ o, StoppingBatches (supp γ) (postD J γ o) (src.den γ) := by
  rintro ⟨⟩ o
  exact .of_forks pattern

private abbrev original := CTm.fix .stoup src
private abbrev converted := toss.ssubst (.fix .stoup dst)

private theorem comparison : CEqLab E output original converted J :=
  simulation_of_stopping (idEq output).left typed equalDst.right MultipleExample.ok.forget
    MultipleExample.priv (terminates_of_total MultipleExample.priv MultipleExample.ok) aggregate workers

private theorem ra : RARunContexts.CtxEq native (thr ℕ).sem (Label.ty output J) ∅
    (Label.fill original) (Label.fill converted) :=
  (simulation_ra_of_stopping (idEq output).left typed equalDst.right MultipleExample.ok.forget
    MultipleExample.priv (terminates_of_total MultipleExample.priv MultipleExample.ok) aggregate workers native).closed
      (thr ℕ).sem_smul (Store.bridge (A := ℕ)).i0

private theorem multi : ¬ Labels.Single J toss := MultipleExample.notSingle

private def turn {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) (r : (model ℕ).sig.R F.ch) :=
  Tree.bind (F.pick ((MultipleExample.branch false).den () (0, i))
    ((MultipleExample.branch true).den () (0, i)) r) (fun v => Tree.bind (mid.den () v) k)

private theorem beginRound {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) :
    Tree.bind (src.den () (0, i)) k = Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (turn i k) := by
  change Tree.bind (Tree.bind (toss.den () (0, i)) _) _ = _
  rw [toss, MultipleExample.change, Labels.choose_den, Tree.bind_assoc, Tree.bind_assoc, F.thrF_op_bind]
  rfl

private theorem again {X : Type} (i : ℕ) (k : Result → (thr ℕ).Tr X) :
    turn i k F.l = writeThen (forkAt 0 (fun _ => launch 0 (fun a => k (.inr (0, a))))) := by
  erw [turn, F.pick_l, Detached.branchCode, Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  rw [Tree.ret_bind]
  change Tree.bind (Tree.bind (hold.den () 0) (spawn.den ())) k = _
  erw [Tree.bind_assoc, holdCode, forkAt, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | _)
  · exact (Tree.ret_bind ..).trans (Detached.seq_spawn 0 k)
  exact Tree.stopT_bind _

-- The root keeps the first handle. The second child is detached, so
-- its ID can disappear even from the support of the whole root part.
private abbrev owned (p : P) (a : ℕ) : P := (p.1, p.2.1.insert a ⟨f 0⟩, p.2.2)
private abbrev add {X : Type} (σ : State X) (a : ℕ) (k : (thr ℕ).Tr X) (p : P) :=
  ((((σ.setThr a Tree.stopT emp).withTbl (σ.toTbl.thIns a (f 0, .running))).setThr 3 k (owned p a)).setTok a (f 0))

private theorem forkStep {X : Type} [Nominal ℕ X] (D avoid : Finset ℕ) {σ : State X}
    {k : ℕ → (thr ℕ).Tr X} {p : P} (fit : Fits (thr ℕ).sem σ emp)
    (ht : σ.pool.val 3 = some (forkAt 0 k, p)) :
    ∃ U a, a ∉ avoid ∧ a ∉ σ.pool.dom ∧ a ∉ p.2.1.dom ∧
      (system X).step (D, σ, .unit) (U, add σ a (k a) p, .unit) ∧ Fits (thr ℕ).sem (add σ a (k a) p) emp := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset
    (avoid ∪ (D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at fresh
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hp⟩, ho⟩, he⟩, hr⟩, hand⟩ := fresh
  have apart : Disjoint {a} (D ∪ supp z.1) := by simp [hk.1, hk.2]
  have fork : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 {a} {a} (add σ a (k a) p) :=
    .fork ht (thr_precise _) rfl (join_comm (join_emp _)) hp ho
      (.fork a _ (FMap.val_eq_none he) (join_hdl_of_not_mem (f 0) hand)) hz.prod hr
  exact ⟨_, a, hs, hp, hand, .mk hz fork apart, fork.fits ⟨_, hz⟩⟩

private theorem flipWrite {X : Type} [Nominal ℕ X] (D : Finset ℕ) {σ : State X} {i : ℕ} {p : P}
    {k : Result → (thr ℕ).Tr X} (fit : Fits (thr ℕ).sem σ emp) (heap : p.1 = memory.1)
    (here : σ.pool.val 3 = some (Tree.bind (src.den () (0, i)) k, p)) :
    let ρ := (σ.setThr 3 (turn i k F.l) p).setThr 3 (forkAt 0 (fun _ => launch 0 (fun a => k (.inr (0, a))))) p
    ∃ U, (system X).SReach (D, σ, .unit) (U, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp := by
  rw [beginRound] at here
  obtain ⟨z, fit⟩ := fit
  obtain ⟨_, rest, j⟩ := Cfg.take_thr fit.prod here
  have act : (model ℕ).Mt.ActStep F.ch z.1 ∅ F.l z.1 :=
    ⟨_, F.step_eq _, .inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  let mid := σ.setThr 3 (turn i k F.l) p
  have flip : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 ∅ (supp z.1 ∪ supp (F.l, z.1)) mid :=
    .base here rest j act j.1
  let next := forkAt 0 (fun _ => launch 0 (fun a => k (.inr (0, a))))
  have hit : mid.pool.val 3 = some (writeThen next, p) := by rw [← again i k]; exact FMap.val_insert_self ..
  obtain ⟨v, fv⟩ := flip.fits ⟨_, fit⟩
  obtain ⟨_, frame, merge⟩ := Cfg.take_thr fv.prod hit
  have own : (model ℕ).Mt.LOut (.inl SEOpD16.write) (0, .num 0) p.1 ∅ PUnit.unit p.1 := heap.symm ▸ writeOut
  obtain ⟨w, jw, st⟩ := LOut.move Heap.w1 (Store.write_stable 0 (.num 0)).1 own merge.1 (Finset.disjoint_empty_left _)
  have write : Pool.Step (model ℕ).Mt (thr ℕ).sem mid emp 3 ∅ (supp v.1 ∪ supp (PUnit.unit, w))
      (mid.setThr 3 next p) := .base hit frame merge st jw
  exact ⟨_, (Relation.ReflTransGen.single (r := (system X).step)
    (EStep.mk (D := D) (q := .unit) (part := (still X).part) fit flip (Finset.disjoint_empty_left _))).tail
    (.mk fv write (Finset.disjoint_empty_left _)), write.fits ⟨_, fv⟩⟩

private theorem advance {X : Type} [Nominal ℕ X] (D : Finset ℕ) {σ : State X} {i : ℕ} {p : P}
    {k : Result → (thr ℕ).Tr X} (fit : Fits (thr ℕ).sem σ emp) (heap : p.1 = memory.1)
    (here : σ.pool.val 3 = some (Tree.bind (src.den () (0, i)) k, p)) :
    ∃ U ρ a b, (system X).SReach (D, σ, .unit) (U, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp ∧
      ρ.pool.val 3 = some (k (.inr (0, b)), owned p a) ∧
      ρ.pool.dom = insert b (insert a σ.pool.dom) ∧ a ∉ σ.pool.dom ∧ b ∉ insert a σ.pool.dom ∧
      ρ.th.val a = some (f 0, .running) ∧ ρ.th.val b = none ∧
      b ∉ supp (((0, i), p) : Entry ℕ key) ∪ supp (owned p a) := by
  let next := fun b => k (.inr (0, b))
  let τ := (σ.setThr 3 (turn i k F.l) p).setThr 3 (forkAt 0 (fun _ => launch 0 next)) p
  obtain ⟨U, run, fit'⟩ := flipWrite D fit heap here
  obtain ⟨V, a, _, ha, _, first, fitting⟩ :=
    forkStep U ∅ (σ := τ) (k := fun _ => launch 0 next) fit' (FMap.val_insert_self ..)
  let c := add τ a (launch 0 next) p
  let g := owned p a
  obtain ⟨W, b, fresh, hb, no, second, ⟨_, fs⟩⟩ :=
    forkStep V (supp (((0, i), p) : Entry ℕ key) ∪ supp g) (σ := c)
      (k := fun b => release b (next b)) fitting (FMap.val_insert_self ..)
  let v := add c b (release b (next b)) g
  let ρ := (v.withTbl (v.toTbl.thDel b)).setThr 3 (next b) g
  have detach : Pool.Step (model ℕ).Mt (thr ℕ).sem v emp 3 ∅ ∅ ρ :=
    .detach (show v.pool.val 3 = some (release b (next b), owned g b) from FMap.val_insert_self ..)
      (.detach b (f 0) .running (join_hdl_of_not_mem _ no) (fun _ h => h) (FMap.val_insert_self ..) rfl)
  have root := FMap.mem_dom_of_eq_some here
  have td : τ.pool.dom = σ.pool.dom := by
    change insert 3 (insert 3 σ.pool.dom) = _
    simp [root]
  have cd : c.pool.dom = insert a σ.pool.dom := by
    change insert 3 (insert a τ.pool.dom) = _
    simp [td, root]
  rw [td] at ha
  rw [cd] at hb
  have ne : a ≠ b := fun e => hb (e ▸ Finset.mem_insert_self ..)
  refine ⟨_, ρ, a, b, ((run.tail first).tail second).tail (.mk fs detach (Finset.disjoint_empty_left _)),
    detach.fits ⟨_, fs⟩, FMap.val_insert_self .., ?_, ha, hb, ?_, FMap.val_erase_self .., fresh⟩
  · change insert 3 (insert 3 (insert b c.pool.dom)) = _
    simp [cd, root]
  exact (FMap.val_erase_of_ne _ ne).trans ((FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..))

private abbrev batchCode (n i : ℕ) := Tree.rounds (src.den ()) n (0, i)

private theorem feedback (n : ℕ) (D : Finset ℕ) {σ : Config} {p : P} {i : ℕ}
    (fit : Fits (thr ℕ).sem σ emp) (heap : p.1 = memory.1)
    (ht : σ.pool.val 3 = some (batchCode (n + 1) i, p)) :
    ∃ V ρ a b w, run.SReach (D, σ, .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (0, b), w) ∧ ρ.pool.dom.card = σ.pool.dom.card + 2*n + 1 ∧
      a ∈ ρ.pool.dom ∧ ρ.th.val a = some (f 0, .running) := by
  induction n generalizing i D σ p with
  | zero =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, τ, a, b, go, ⟨_, ft⟩, root, dom, ha, hb, live, _⟩ := advance D fit heap ht
    let ρ := (τ.dropThr 3).putOut 3 (.inr (0, b)) (owned p a)
    have post : Pool.Step (model ℕ).Mt (thr ℕ).sem τ emp 3 ∅ ∅ ρ := .ret root
    have ne : a ≠ 3 := fun e => ha (e.symm ▸ FMap.mem_dom_of_eq_some ht)
    refine ⟨_, ρ, a, b, _, go.tail (.mk ft post (Finset.disjoint_empty_left _)), FMap.val_insert_self ..,
      ?_, ?_, live⟩
    · change (τ.pool.dom.erase 3).card = _
      rw [Finset.card_erase_of_mem (FMap.mem_dom_of_eq_some root), dom, Finset.card_insert_of_notMem hb,
        Finset.card_insert_of_notMem ha]
      rfl
    change a ∈ τ.pool.dom.erase 3
    simp [dom, ne]
  | succ n ih =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, τ, a, b, go, ft, root, dom, ha, hb, _⟩ := advance D fit heap ht
    obtain ⟨V, ρ, j, k, w, tail, out, card, live⟩ := ih U (p := owned p a) ft heap root
    refine ⟨V, ρ, j, k, w, go.trans tail, out, ?_, live⟩
    rw [card, dom, Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem ha]
    omega

private theorem withPeers (n : ℕ) :
    ∃ V ρ a b w, run.SReach (names 1, Detached.init (batchCode (n + 1) 1), .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (0, b), w) ∧ ρ.pool.dom.card = 2*(n+1) ∧
      a ∈ ρ.pool.dom ∧ ρ.th.val a = some (f 0, .running) := by
  obtain ⟨V, ρ, a, b, w, go, out, count, live⟩ := feedback n (names 1)
    (σ := Detached.init (batchCode (n+1) 1)) ⟨_, fitsAt_one (join_emp _)⟩ rfl (FMap.val_single_self ..)
  change ρ.pool.dom.card = ({3} : Finset ℕ).card + 2*n + 1 at count
  rw [Finset.card_singleton] at count
  exact ⟨V, ρ, a, b, w, go, out, by omega, live⟩

private theorem failsDetached :
    ¬ DetachedBatches (supp (𝔸 := ℕ) (() : (model ℕ).env [])) (postD J () Obs.none) (src.den ()) := by
  intro h
  obtain ⟨m, pos, detached⟩ := h watch _ _ _ _ _ _ _ (input 1) (admitted 1)
    (start 1) ⟨_, fitsAt_one (join_emp _)⟩ 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨_, ρ, a, _, _, steps, out, _, here, live⟩ := withPeers n
  obtain ⟨⟨c, p⟩, hit⟩ := FMap.mem_dom_iff.mp here
  rw [(detached _ _ _ _ _ steps.reach out a c p hit).1] at live
  cases live

private abbrev arg (i : ℕ) (p : P) : Entry ℕ key := ((0, i), p)
private abbrev spinning (i : ℕ) := Tree.dagger (src.den ()) (0, i)
private abbrev Cut := {z : Finset ℕ × State Unit × ℕ × P //
  Fits (thr ℕ).sem z.2.1 emp ∧ z.2.2.2.1 = memory.1 ∧ z.2.1.pool.val 3 = some (spinning z.2.2.1, z.2.2.2)}

private theorem loss {b : ℕ} {p : P} (hp : p.1 = memory.1) (fresh : b ∉ supp p) :
    LostName toss () (arg b p) b := by
  have ex : (model ℕ).Mt.Exits (Labels.base toss () (0, b)) p.1 ∅ (.inl 0) p.1 := by
    rw [hp]
    exact Detached.alternatives false b
  refine ⟨.inl 0, p.1, ex, ?_⟩
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  have cell : 0 ∈ supp (𝔸 := ℕ) p := by
    rw [supp_prod p.1 p.2, hp, Heap.supp_single]
    simp
  have ne : b ≠ 0 := fun eq => fresh (eq.symm ▸ cell)
  change b ∈ (supp ((0, b) : ℕ × ℕ) ∪ supp p.1) \ (supp (() : (model ℕ).env []) ∪ supp (.inl 0 : ℕ ⊕ ℕ) ∪ supp p)
  rw [no, supp_inl, supp_prod (0 : ℕ) b]
  simp [Nom.supp_name, ne, fresh]

private def grows (x y : Cut) : Prop :=
  let (D, σ, i, p) := x.val
  let (U, ρ, b, w) := y.val
  (system Unit).SReach (D, σ, .unit) (U, ρ, .unit) ∧
    ∃ a, ρ.pool.dom = insert b (insert a σ.pool.dom) ∧ a ∉ σ.pool.dom ∧ b ∉ insert a σ.pool.dom ∧
      ρ.th.val a = some (f 0, .running) ∧ ρ.th.val b = none ∧
      b ∉ supp (arg i p) ∧ LostName toss () (arg b w) b

private theorem repeated :
    ∃ path : ℕ → Cut, (path 0).val = (names 1, root original, 1, memory) ∧
      ∀ n, grows (path n) (path (n + 1)) := by
  have next : ∀ x : Cut, ∃ y, grows x y := by
    rintro ⟨⟨D, σ, i, p⟩, fit, heap, hit⟩
    change σ.pool.val 3 = some (spinning i, p) at hit
    rw [spinning, Tree.dagger_fix] at hit
    obtain ⟨U, ρ, a, b, go, hf, rt, dom, ha, hb, live, gone, away⟩ := advance D fit heap hit
    simp only [Finset.mem_union, not_or] at away
    exact ⟨⟨(U, ρ, b, owned p a), hf, heap, rt⟩, go, a, dom, ha, hb, live, gone, away.1,
      loss (p := owned p a) heap away.2⟩
  have code : original.den () (0, 1) = spinning 1 := Tree.bind_ret _
  let first : Cut := ⟨(names 1, root original, 1, memory), ⟨_, fitsAt_one (join_emp _)⟩, rfl,
    by rw [← code]; exact FMap.val_single_self ..⟩
  let path : ℕ → Cut := Nat.rec first (fun _ x => (next x).choose)
  exact ⟨path, rfl, fun n => (next (path n)).choose_spec⟩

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

end
end SSA.Designated.SC.Std.PrivateStore.Repeated.Stopping
