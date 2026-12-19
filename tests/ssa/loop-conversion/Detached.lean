module

import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.Immediate.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Detached.RA.Thms
import Silmaril.SSA.LoopConversion.Alternatives.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import all tests.ssa.«loop-conversion».SingleOutcome
import all tests.ssa.«loop-conversion».Directional
import all tests.ssa.«loop-conversion».MultipleOutcomes

/-! A multi-outcome client on Neel Krishnaswami's standard SC heap.
Only the test uses the private fixtures of earlier clients.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../docs/ssa/ssa-v2/comparisons/loop-detached.md). -/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated.Detached

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private abbrev old : sigD16.LTy := .prod key key
private abbrev target := MultipleExample.tagged
private abbrev before := LTyR.prod J J
private abbrev after := MultipleExample.target
private abbrev toss := MultipleExample.change
private abbrev forget : Label (A := ℕ) target old := .pair toss toss
private abbrev stopNow {m : sigD16.LTy} : Label (A := ℕ) (.prod done m) loc :=
  .lam (.app (.fst .stoup) .unit)
private def tag (b : Bool) : Label (A := ℕ) old key := if b then .snd .stoup else .fst .stoup
private abbrev split (b : Bool) : Label (A := ℕ) (.prod done old) target :=
  .pair (.slet (Labels.edge (tag b)) spawn) stopNow
private abbrev src : Label (A := ℕ) (.prod done old) old :=
  .pair (.slet (split false) toss) (.slet (split true) toss)
private abbrev core : Label (A := ℕ) (.prod done target) target :=
  .pair (.slet (Labels.edge toss) spawn) stopNow
private abbrev step0 : Label (A := ℕ) (.prod done target) loc := .slet (Labels.edge toss) spawn
private abbrev extra0 := step0.slet ((put 2).ssubst (put 0))
private abbrev dst : Label (A := ℕ) (.prod done target) target := .pair extra0 stopNow

private theorem vh : CValidLabT after forget before :=
  SafeRel.ValidLab.pair (R := scTot (thr ℕ)) MultipleExample.ok MultipleExample.ok
private theorem ph : Labels.Private forget :=
  ⟨⟨MultipleExample.priv.1, MultipleExample.priv.1⟩, fun γ x => by
    cases x <;> exact MultipleExample.priv.2 γ _⟩

private theorem multi : ¬ Labels.Single before forget := by
  intro one
  exact MultipleExample.notSingle (fun γ x w h => one γ (.inl x) w h)

private theorem exit_ok {m : sigD16.LTy} (M : LTyR (thr ℕ).parts [] m) :
    CValidLab (.prod output M) stopNow (holds 1) := by
  intro γ x q _ D hx _
  exact safeD_retRev (((stopNow (m := m)).funSupports_den γ).apply x |>.mono (Finset.coe_subset.mpr hx))
    ⟨∅, trivial⟩

private theorem edge_ok {O : LTyR (thr ℕ).parts [] done} {m m' : sigD16.LTy}
    {I : LTyR (thr ℕ).parts [] m} {M : LTyR (thr ℕ).parts [] m'}
    {a : Label (A := ℕ) m' m} (v : CValidLab M a I) :
    CEqLab E (.prod O M) (Labels.edge a) (Labels.edge a) (.prod O I) := by
  have i := idEq (.prod O M)
  apply i.fst.pair
  intro γ x p mem D hx hp
  rw [← CTm.den_slet_beta]
  exact (i.snd.slet (CEqLab.refl equivariantD16 Heap.w1 v)) γ x p mem D hx hp

private theorem invisible {O : LTyR (thr ℕ).parts [] done} (h : CValidLab (.prod O J) spawn K) :
    CEqLab E (.prod O after) step0 extra0 K := by
  have base := (edge_ok MultipleExample.ok.forget).slet (CEqLab.refl equivariantD16 Heap.w1 h)
  intro γ x p mem D hx hp
  have both := (base.slet (undo 0 2).symm) γ x p mem D hx hp
  rw [CTm.den_stoup_slet] at both
  exact both

private theorem restoredDst : CEqLab E (.prod output after) core dst after :=
  (invisible vs).pair (CEqLab.refl equivariantD16 Heap.w1 (exit_ok after))

private theorem typed : CValidLab (.prod output before) src before ∧ CValidLab (.prod output after) dst after := by
  have worker : CEqLab E (.prod output J) spawn spawn K := CEqLab.refl equivariantD16 Heap.w1 vs
  have put : CEqLab E after toss toss J := CEqLab.refl equivariantD16 Heap.w1 MultipleExample.ok.forget
  have step (b : Bool) : CEqLab E (.prod output before) (split b) (split b) after := by
    have side : CValidLab before (tag b) J := by
      cases b
      · exact (idEq before).fst.left
      · exact (idEq before).snd.left
    exact ((edge_ok side).slet worker).pair (CEqLab.refl equivariantD16 Heap.w1 (exit_ok before))
  exact ⟨(((step false).slet put).pair ((step true).slet put)).left, restoredDst.right⟩

private abbrev bits := (ℕ × ℕ) ⊕ (ℕ × ℕ)
private def keep (b : Bool) (v : ℕ × ℕ) : bits := if b then .inr v else .inl v

private theorem edge_r {m m' : sigD16.LTy} (a : Label (A := ℕ) m' m) (x : (model ℕ).lab m) :
    (Labels.edge (k := done) a).den () (.inr x) = Tree.bind (a.den () x) (fun y => Tree.ret (.inr y)) := by
  exact CTm.den_ssubst_lab a (.snd .stoup) () x

private theorem kept (b : Bool) (x : ℕ × ℕ) : (Labels.edge (k := done) (tag b)).den () (.inr x) =
    Tree.ret (.inr (keep b x)) := by
  rw [edge_r]
  cases b <;> exact Tree.ret_bind ..

private theorem split_eq (b : Bool) (x : ℕ ⊕ ℕ) :
    Tree.bind ((split b).den () x) ((Labels.edge forget).den ()) = core.den () x := by
  cases x with
  | inr x => exact Tree.ret_bind ..
  | inl x =>
    change Tree.bind (Tree.bind (spawn.den () x) ((Labels.edge (tag b)).den ())) _ =
      Tree.bind (spawn.den () x) ((Labels.edge toss).den ())
    rw [Tree.bind_assoc]
    refine congrArg _ (funext ?_)
    rintro (y | z)
    · exact Tree.ret_bind ..
    rw [kept, Tree.ret_bind, edge_r, edge_r]
    cases b <;> rfl

private theorem same (x : bits) :
    (src.ssubst (Labels.edge forget)).den () x = (forget.ssubst core).den () x := by
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  have both (b : Bool) (v : ℕ × ℕ) :
      Tree.bind (Tree.bind (toss.den () v) ((split b).den ())) ((Labels.edge forget).den ()) =
        Tree.bind (toss.den () v) (core.den ()) := by
    rw [Tree.bind_assoc]
    exact congrArg _ (funext (split_eq b))
  cases x with
  | inl v => exact both false v
  | inr v => exact both true v

private theorem aggregate : UniformDer.Square E output before after src dst forget := by
  rintro ⟨⟩ x p mem D hx hp
  have h := restoredDst.slet (CEqLab.refl equivariantD16 Heap.w1 vh.forget)
  change RelAt E _ _ _ ((src.ssubst (Labels.edge forget)).den () x) ((forget.ssubst dst).den () x) _
  rw [same, ← CTm.den_slet_beta, ← CTm.den_slet_beta]
  exact h () x p mem D hx hp

private abbrev F := (model ℕ).flipS
private abbrev keyOf := ℕ × ℕ

private theorem branchCode (b : Bool) (x : keyOf) :
    (MultipleExample.branch b).den () x =
      Tree.node ⟨.inl (.inl SEOpD16.write), (x.1, .num b.toNat)⟩
        (fun _ => Tree.ret (MultipleExample.result b x.1)) := by
  change Tree.bind ((MultipleExample.store b.toNat).den () x) _ = _
  rw [MultipleExample.store_den, put_den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model ℕ).sig) (.inl SEOpD16.write) (x.1, .num b.toNat), Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  erw [Tree.thrF_ret, Tree.ret_bind]
  cases b <;> rfl

private theorem seq_spawn {X : Type} (x : ℕ) (k : Result → (thr ℕ).Tr X) :
    Tree.bind (spawn.den () x) k = launch x (fun a => k (.inr (x, a))) := by
  erw [den, launch, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | _)
  · change Tree.bind (release a (Tree.ret (.inr (x, a)))) k = release a _
    erw [release, Tree.bind_node]
    exact congrArg _ (funext fun _ => Tree.ret_bind _ k)
  exact Tree.stopT_bind k

private theorem edges (b : Bool) (x : ℕ) :
    (split b).den () (.inl x) = launch x (fun a => Tree.ret (.inr (keep b (x, a)))) := by
  change Tree.bind (spawn.den () x) _ = _
  rw [seq_spawn]
  exact congrArg _ (funext fun _ => kept ..)

private theorem pattern (x : bits) : Immediate none (src.den () x) := by
  have flip (v : keyOf) : Immediate none (toss.den () v) := by
    rw [toss, MultipleExample.change, Labels.choose_den, F.thrF_op_bind]
    apply Immediate.base
    intro b
    unfold Machine.Sched.pick
    split <;> rw [branchCode] <;> exact .base (fun _ => .ret _)
  have branch (b : Bool) (v : ℕ ⊕ ℕ) : Immediate none ((split b).den () v) := by
    cases v with
    | inr _ => exact .ret _
    | inl x =>
      rw [edges]
      exact .fork .stop (fun _ => .detach (.ret _))
  cases x with
  | inl v => exact (flip v).bind (branch false)
  | inr v => exact (flip v).bind (branch true)

private theorem workers : ∀ γ o, DetachedBatches (supp γ) (postD before γ o) (src.den γ) := by
  rintro ⟨⟩ o
  exact .of_immediate pattern

private abbrev original := CTm.fix .stoup src
private abbrev converted := forget.ssubst (.fix .stoup dst)

private theorem comparison : CEqLab E output original converted before :=
  simulation_of_detached (idEq output).left typed.1 typed.2 vh.forget ph (terminates_of_total ph vh) aggregate workers

private theorem ra : RARunContexts.CtxEq native (thr ℕ).sem (Label.ty output before) ∅
    (Label.fill original) (Label.fill converted) :=
  (simulation_ra_of_detached (idEq output).left typed.1 typed.2 vh.forget ph
    (terminates_of_total ph vh) aggregate workers native).closed (thr ℕ).sem_smul (Store.bridge (A := ℕ)).i0

private abbrev reply := Unit ⊕ bits
private abbrev seed (b : Bool) (i : ℕ) : bits := keep b (0, i)

private def turn {X : Type} (b : Bool) (i : ℕ) (k : reply → (thr ℕ).Tr X) (r : (model ℕ).sig.R F.ch) :=
  Tree.bind (F.pick ((MultipleExample.branch false).den () (0, i))
    ((MultipleExample.branch true).den () (0, i)) r) (fun v => Tree.bind ((split b).den () v) k)

private theorem beginRound {X : Type} (b : Bool) (i : ℕ) (k : reply → (thr ℕ).Tr X) :
    Tree.bind (src.den () (seed b i)) k = Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (turn b i k) := by
  have eq : src.den () (seed b i) = Tree.bind (toss.den () (0, i)) ((split b).den ()) := by cases b <;> rfl
  rw [eq, toss, MultipleExample.change, Labels.choose_den, Tree.bind_assoc, Tree.bind_assoc, F.thrF_op_bind]
  rfl

private theorem again {X : Type} (b : Bool) (i : ℕ) (k : reply → (thr ℕ).Tr X) :
    turn b i k F.l = writeThen (launch 0 (fun a => k (.inr (seed b a)))) := by
  erw [turn, F.pick_l, branchCode, Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  rw [Tree.ret_bind]
  change Tree.bind (Tree.bind (spawn.den () 0) ((Labels.edge (tag b)).den ())) k = _
  rw [Tree.bind_assoc, seq_spawn]
  exact congrArg _ (funext fun a => by rw [kept, Tree.ret_bind])

private theorem leave {X : Type} (b : Bool) (i : ℕ) (k : reply → (thr ℕ).Tr X) :
    turn b i k F.r = Tree.node ⟨.inl (.inl SEOpD16.write), (0, .num 1)⟩ (fun _ => k (.inl ())) := by
  erw [turn, F.pick_r, branchCode, Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  rw [Tree.ret_bind]
  exact Tree.ret_bind ..

private theorem pick {X : Type} [Nominal ℕ X] (D : Finset ℕ) {σ : State X}
    (fit : Fits (thr ℕ).sem σ emp) {k : (model ℕ).sig.R F.ch → (thr ℕ).Tr X}
    (root : σ.pool.val 3 = some (Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ k, memory))
    (b : (model ℕ).sig.R F.ch) (ok : b = F.l ∨ b = F.r) :
    ∃ U, (system X).step (D, σ, .unit) (U, σ.setThr 3 (k b) memory, .unit) ∧
      Fits (thr ℕ).sem (σ.setThr 3 (k b) memory) emp := by
  obtain ⟨z, fz⟩ := fit
  obtain ⟨r, rest, j⟩ := Cfg.take_thr fz.prod root
  have act : (model ℕ).Mt.ActStep F.ch z.1 ∅ b z.1 := by
    refine ⟨_, F.step_eq _, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    rcases ok with rfl | rfl
    · exact .inl rfl
    exact .inr rfl
  have step : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 ∅ (supp z.1 ∪ supp (b, z.1))
      (σ.setThr 3 (k b) memory) := .base root rest j act j.1
  exact ⟨_, .mk fz step (Finset.disjoint_empty_left _), step.fits ⟨_, fz⟩⟩

private theorem nextPeer {X : Type} [Nominal ℕ X] (s D : Finset ℕ) {σ : State X}
    (fit : Fits (thr ℕ).sem σ emp) (b : Bool) (i : ℕ) (k : reply → (thr ℕ).Tr X)
    (here : σ.pool.val 3 = some (Tree.bind (src.den () (seed b i)) k, memory)) :
    ∃ U ρ a, (system X).SReach (D, σ, .unit) (U, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp ∧
      ρ.pool.val 3 = some (k (.inr (seed b a)), memory) ∧ ρ.pool.dom = insert a σ.pool.dom ∧
      ρ.th.val a = none ∧ a ∉ σ.pool.dom ∧ a ∉ s := by
  rw [beginRound] at here
  obtain ⟨V, hit, ff⟩ := pick D fit here _ (.inl rfl)
  rw [again] at hit ff
  obtain ⟨U, ρ, a, go, ok, root, dom, detached, fresh, avoid⟩ := advance s V _ _ ff (FMap.val_insert_self ..)
  have keep : insert 3 σ.pool.dom = σ.pool.dom := Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some here)
  change ρ.pool.dom = insert a (insert 3 σ.pool.dom) at dom
  change a ∉ insert 3 σ.pool.dom at fresh
  rw [keep] at dom fresh
  exact ⟨U, ρ, a, go.head hit, ok, root, dom, detached, fresh, avoid⟩

private abbrev batchCode (n : ℕ) (b : Bool) (i : ℕ) := Tree.rounds (src.den ()) n (seed b i)
private abbrev init {X : Type} (c : (thr ℕ).Tr X) : State X := Cfg.one Tbl.nil 3 c memory none

private theorem feedback (n : ℕ) (b : Bool) (D : Finset ℕ) {σ : State reply} (i : ℕ)
    (fit : Fits (thr ℕ).sem σ emp) (ht : σ.pool.val 3 = some (batchCode (n + 1) b i, memory)) :
    ∃ V ρ a, (system reply).SReach (D, σ, .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (seed b a), memory) ∧ ρ.pool.dom.card = σ.pool.dom.card + n := by
  induction n generalizing i D σ with
  | zero =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, τ, a, go, ⟨_, ft⟩, root, dom, _, fresh, _⟩ := nextPeer ∅ D fit b i _ ht
    let ρ := (τ.dropThr 3).putOut 3 (.inr (seed b a)) memory
    have post : Pool.Step (model ℕ).Mt (thr ℕ).sem τ emp 3 ∅ ∅ ρ := .ret root
    refine ⟨_, ρ, a, go.tail (.mk ft post (Finset.disjoint_empty_left _)), FMap.val_insert_self .., ?_⟩
    change (τ.pool.dom.erase 3).card = _
    rw [Finset.card_erase_of_mem (FMap.mem_dom_of_eq_some root), dom, Finset.card_insert_of_notMem fresh]
    rfl
  | succ n ih =>
    rw [batchCode, Tree.rounds_succ] at ht
    obtain ⟨U, τ, a, go, ft, root, dom, _, fresh, _⟩ := nextPeer ∅ D fit b i _ ht
    obtain ⟨V, ρ, j, tail, out, card⟩ := ih U a ft root
    refine ⟨V, ρ, j, go.trans tail, out, ?_⟩
    rw [card, dom, Finset.card_insert_of_notMem fresh]
    omega

private theorem namesOK (b : Bool) (i : ℕ) :
    supp (𝔸 := ℕ) (() : (model ℕ).env []) ∪ supp (seed b i) ⊆ names i := by
  have eq : supp (𝔸 := ℕ) (seed b i) = supp (entry i).1 := by
    cases b
    · exact supp_inl _
    · exact supp_inr _
  exact eq.symm ▸ input i

private theorem withPeers (b : Bool) (n : ℕ) :
    ∃ V ρ a, (system reply).SReach (names 1, init (batchCode (n + 1) b 1), .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (seed b a), memory) ∧ ρ.pool.dom.card = n + 1 := by
  obtain ⟨V, ρ, a, go, out, card⟩ := feedback n b (names 1) (σ := init (batchCode (n + 1) b 1)) 1
    ⟨_, fitsAt_one (join_emp _)⟩ (FMap.val_single_self ..)
  refine ⟨V, ρ, a, go, out, ?_⟩
  change ρ.pool.dom.card = ({3} : Finset ℕ).card + n at card
  simpa [Nat.add_comm] using card

private theorem failsDrain :
    ¬ DrainedBatches (supp (𝔸 := ℕ) (() : (model ℕ).env [])) (postD before () Obs.none) (src.den ()) := by
  intro h
  obtain ⟨m, pos, empty⟩ := h (still reply) _ _ _ _ _ _ _ (namesOK false 1) (admitted 1)
    (start 1) ⟨_, fitsAt_one (join_emp _)⟩ 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨_, _, _, steps, out, count⟩ := withPeers false n
  rw [empty _ _ _ _ _ steps.reach out, Finset.card_empty] at count
  exact Nat.zero_ne_add_one n count

private theorem threaded : ¬ src.Local ∧ ¬ dst.Local :=
  ⟨fun h => h.1.1.1.2, fun h => h.1.1.2⟩

private theorem alternatives (b : Bool) (i : ℕ) :
    (model ℕ).Mt.Exits (Labels.base forget () (seed false i)) memory.1 ∅
      (MultipleExample.result b 0) (Heap.single 0 (.num b.toNat)) := by
  have ex : (model ℕ).Mt.Exits (Labels.base (MultipleExample.branch b) () (0, i)) memory.1 ∅
      (MultipleExample.result b 0) (Heap.single 0 (.num b.toNat)) := by
    rw [MultipleExample.branch_base, Store.write_exit (by simp), SSA.Std.set_single]
    exact ⟨rfl, rfl⟩
  apply (Labels.choose_exits ..).mpr
  cases b
  · exact .inl ex
  exact .inr ex

-- Consecutive cuts of one loop execution, retaining the earlier peers.
private abbrev arg (i : ℕ) : Entry ℕ old := (seed false i, memory)
private abbrev spinning (i : ℕ) := Tree.dagger (src.den ()) (seed false i)
private abbrev Cut := {z : Finset ℕ × State Unit × ℕ //
  Fits (thr ℕ).sem z.2.1 emp ∧ z.2.1.pool.val 3 = some (spinning z.2.2, memory)}

private theorem loss {i : ℕ} (hi : i ≠ 0) : LostName forget () (arg i) i := by
  refine ⟨.inl 0, memory.1, alternatives false i, ?_⟩
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  change i ∈ (supp (.inl (0, i) : bits) ∪ supp memory.1) \ (supp (() : (model ℕ).env []) ∪
    supp (.inl 0 : ℕ ⊕ ℕ) ∪ supp memory)
  rw [no, supp_inl, supp_inl, supp_prod, supp_prod, Heap.supp_single, Val.supp_num,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)]
  simp [Nom.supp_name, hi]

private def freshLoss (x y : Cut) : Prop :=
  let (D, σ, i) := x.val
  let (U, ρ, a) := y.val
  (system Unit).SReach (D, σ, .unit) (U, ρ, .unit) ∧
    ρ.pool.dom = insert a σ.pool.dom ∧ a ∉ σ.pool.dom ∧ ρ.th.val a = none ∧
    a ∉ supp (arg i) ∧ LostName forget () (arg a) a

private theorem repeated :
    ∃ p : ℕ → Cut, (p 0).val = (names 1, init (original.den () (seed false 1)), 1) ∧
      ∀ n, freshLoss (p n) (p (n + 1)) := by
  have next : ∀ x : Cut, ∃ y, freshLoss x y := by
    rintro ⟨⟨D, σ, i⟩, fit, hit⟩
    change σ.pool.val 3 = some (spinning i, memory) at hit
    rw [spinning, Tree.dagger_fix] at hit
    obtain ⟨U, ρ, a, steps, hf, root, dom, gone, fresh, away⟩ := nextPeer (names i) D fit false i _ hit
    have bounded : supp (arg i) ⊆ names i := by
      rw [arg, supp_prod]
      exact Finset.union_subset (Finset.subset_union_right.trans (namesOK false i)) (owns i)
    exact ⟨⟨(U, ρ, a), hf, root⟩, steps, dom, fresh, gone, fun h => away (bounded h),
      loss (fun e => away (by simp [names, e]))⟩
  have code : original.den () (seed false 1) = spinning 1 := Tree.bind_ret _
  let first : Cut := ⟨(names 1, init (original.den () (seed false 1)), 1), ⟨_, fitsAt_one (join_emp _)⟩,
    by rw [← code]; exact FMap.val_single_self ..⟩
  let path : ℕ → Cut := Nat.rec first (fun _ x => (next x).choose)
  exact ⟨path, rfl, fun n => (next (path n)).choose_spec⟩

-- Fix one conversion outcome throughout the square. The destination
-- can then post only one of the two summands, even with live siblings.
private abbrev fixed (b : Bool) : Label (A := ℕ) target old :=
  .pair (MultipleExample.branch b) (MultipleExample.branch b)
private abbrev first (b : Bool) := src.ssubst (Labels.edge (fixed b))
private abbrev second (b : Bool) := (fixed b).ssubst dst
private abbrev result := Unit ⊕ (ℕ ⊕ ℕ)
private def voidLoc : LTyR (thr ℕ).parts [] loc :=
  .arr _ ⟨fun _ => ∅, fun _ _ _ m => m⟩ Fx.one
private def allowed (b : Bool) : LTyR (thr ℕ).parts [] (.prod done target) :=
  if b then .prod output (.prod voidLoc voidLoc) else .prod never after

private theorem fixedValid (b : Bool) : CValidLabT after (fixed b) before :=
  SafeRel.ValidLab.pair (R := scTot (thr ℕ)) (MultipleExample.branch_ok b) (MultipleExample.branch_ok b)

private theorem restricted (b : Bool) : CValidLab (allowed b) (second b) before := by
  let side : Label (A := ℕ) (.prod done target) loc :=
    if b then stopNow else extra0
  have ok : CValidLab (allowed b) side (holds b.toNat) := by
    cases b
    · exact (invisible noLeft).right
    exact exit_ok (.prod voidLoc voidLoc)
  have valid : CValidLab (allowed b) (.slet side (MultipleExample.store b.toNat)) J :=
    ((CEqLab.refl (E := E) equivariantD16 Heap.w1 ok).slet
      (CEqLab.refl equivariantD16 Heap.w1 (MultipleExample.store_ok b.toNat).forget)).left
  have code (v : keyOf) : Tree.bind ((MultipleExample.branch b).den () v) (dst.den ()) =
      Tree.bind ((MultipleExample.store b.toNat).den () v) (side.den ()) := by
    change Tree.bind (Tree.bind ((MultipleExample.store b.toNat).den () v) _) _ = _
    rw [Tree.bind_assoc]
    refine congrArg _ (funext fun x => ?_)
    cases b <;> exact Tree.ret_bind ..
  rintro ⟨⟩ (v | v) p h D names hp <;> rw [second, CTm.den_ssubst_lab]
  all_goals
    change (model ℕ).Mt.SafeDRev _ _ _ D (Tree.bind ((MultipleExample.branch b).den () v) _) _
    rw [code]
    apply valid () v p h D _ hp
    simpa [supp_inl, supp_inr] using names

private abbrev changed : Part ℕ (Heap ℕ) (thr ℕ).Fml := (Heap.single 0 (.num 1), emp)
private abbrev writeOne {X : Type} (x : X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inl (.inl SEOpD16.write), (0, .num 1)⟩ (fun _ => Tree.ret x)

private theorem postOne {X : Type} [Nominal ℕ X] (D : Finset ℕ) {σ : State X} {x : X}
    (fit : Fits (thr ℕ).sem σ emp) (hit : σ.pool.val 3 = some (writeOne x, memory)) :
    ∃ V ρ, (system X).SReach (D, σ, .unit) (V, ρ, .unit) ∧ ρ.out.val 3 = some (x, changed) := by
  have act : (model ℕ).Mt.step (writeA 0 (.num 1)) memory.1 = some {Res.mk ∅ (PUnit.unit, changed.1)} := by
    refine ((mt_step SEOpD16.write (0, .num 1) memory.1).trans (step_writeD16 ..)).trans ?_
    rw [ite_eq_left (by simp), SSA.Std.set_single]
    rfl
  have localOut : (model ℕ).Mt.LOut (.inl SEOpD16.write) (0, .num 1) memory.1 ∅ PUnit.unit changed.1 :=
    ⟨fun e => Option.some_ne_none _ (act.symm.trans e), Finset.disjoint_empty_left _, emp, _, _, join_emp _,
      ⟨_, act, Set.mem_singleton _, Finset.empty_subset _, Finset.disjoint_empty_left _⟩, join_emp _⟩
  obtain ⟨z, fit⟩ := fit
  obtain ⟨_, rest, j⟩ := Cfg.take_thr fit.prod hit
  obtain ⟨w, jw, step⟩ := LOut.move Heap.w1 (Store.write_stable 0 (.num 1)).1 localOut j.1
    (Finset.disjoint_empty_left _)
  let mid := σ.setThr 3 (Tree.ret x) changed
  have write : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 ∅ (supp z.1 ∪ supp (PUnit.unit, w)) mid :=
    .base hit rest j step jw
  obtain ⟨_, fm⟩ := write.fits ⟨_, fit⟩
  have done : Pool.Step (model ℕ).Mt (thr ℕ).sem mid emp 3 ∅ ∅ ((mid.dropThr 3).putOut 3 x changed) :=
    .ret (FMap.val_insert_self ..)
  exact ⟨_, _, (Relation.ReflTransGen.single (r := (system X).step)
    (EStep.mk (D := D) (q := .unit) (part := (still X).part) fit write (Finset.disjoint_empty_left _))).tail
    (.mk fm done (Finset.disjoint_empty_left _)), FMap.val_insert_self ..⟩

private abbrev forbidden (b : Bool) : result := if b then .inr (.inr 0) else .inl ()

private theorem differentReturn (b : Bool) :
    ∃ V ρ, (system result).SReach (names 1, init ((first b).den () (seed false 1)), .unit) (V, ρ, .unit) ∧
      ρ.out.val 3 = some (forbidden b, changed) := by
  let σ := init ((first b).den () (seed false 1))
  have fit : Fits (thr ℕ).sem σ emp := ⟨_, fitsAt_one (join_emp _)⟩
  have hit : σ.pool.val 3 =
      some (Tree.bind (src.den () (seed false 1)) ((Labels.edge (fixed b)).den ()), memory) := by
    rw [← CTm.den_ssubst_lab]
    exact FMap.val_single_self ..
  cases b
  · rw [beginRound] at hit
    obtain ⟨U, go, ff⟩ := pick (names 1) fit hit _ (.inr rfl)
    rw [leave] at go ff
    obtain ⟨V, ρ, path, out⟩ := postOne U (x := forbidden false) ff (FMap.val_insert_self ..)
    exact ⟨V, ρ, path.head go, out⟩
  obtain ⟨U, τ, a, go, ff, rt, _⟩ := nextPeer ∅ (names 1) fit false 1 _ hit
  have eq : (Labels.edge (k := done) (fixed true)).den () (.inr (seed false a)) = writeOne (forbidden true) := by
    rw [edge_r]
    change Tree.bind ((MultipleExample.branch true).den () (0, a)) _ = _
    rw [branchCode, Tree.bind_node]
    exact congrArg _ (funext fun _ => Tree.ret_bind ..)
  rw [eq] at rt
  obtain ⟨V, ρ, path, out⟩ := postOne U ff rt
  exact ⟨V, ρ, go.trans path, out⟩

private theorem noBranch (b : Bool) : ¬ Labels.Ordered before (first b) (second b) := by
  intro le
  have e := le () (seed false 1) (memory, Obs.none) (admittedHere 1) (names 1) (namesOK false 1) (owns 1)
  have h := restricted b () (seed false 1) (memory, Obs.none) (admittedHere 1) (names 1) (namesOK false 1) (owns 1)
  have vr := h.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have lower := LeR.validRuns Heap.w1 (fun _ _ _ _ _ _ he => he) e vr
  obtain ⟨D, ρ, steps, out⟩ := differentReturn b
  have ok := lower.runs (still result) _ _ 3 _ _ subset_rfl (start 1) (stopOk_empty _)
    ⟨_, fitsAt_one (join_emp _)⟩ D ρ _ steps.reach
  obtain ⟨_, bad⟩ := (ok.out _ _ _ out).2
  cases b <;> exact bad

-- After choosing 0 and writing it, the source forks. The target
-- writes 2 before restoring 0 and forking.
private theorem treesDiffer : original.den () (seed false 1) ≠ converted.den () (seed false 1) := by
  intro eq
  have os : original.den () (seed false 1) = spinning 1 := Tree.bind_ret _
  rw [os, spinning, Tree.dagger_fix, beginRound, converted, CTm.den_ssubst_lab] at eq
  change Tree.node _ _ = Tree.bind (toss.den () (0, 1)) _ at eq
  rw [toss, MultipleExample.change, Labels.choose_den, Tree.bind_assoc, F.thrF_op_bind] at eq
  have continuations := Tree.node_inj eq
  have h := congrFun continuations F.l
  rw [again] at h
  dsimp only at h
  erw [F.pick_l, branchCode, Tree.bind_node] at h
  have e := congrFun (Tree.node_inj h) PUnit.unit
  erw [Tree.ret_bind] at e
  change launch 0 _ = Tree.bind (Tree.dagger (dst.den ()) (.inl 0)) Tree.ret at e
  rw [Tree.bind_ret, Tree.dagger_fix] at e
  change launch 0 _ = Tree.bind (Tree.bind (((put 2).ssubst (put 0)).den () 0) (step0.den ())) _ at e
  rw [CTm.den_ssubst_lab, Tree.bind_assoc, Tree.bind_assoc, putNext] at e
  exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj e))

end
end SSA.Designated.SC.Std.PrivateStore.Repeated.Detached
