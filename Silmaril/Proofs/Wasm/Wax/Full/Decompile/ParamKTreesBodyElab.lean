module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLitElab

@[expose] public section

/-! # Proofs: production elaboration of located `KTree` bodies

* `elabAt_shaped`: induction on `KTree.Shaped`, following #9003's `elabAt_shaped`, under the
  flexible invariant `StoreInvS` (`KTreesLitElab`). The only exception in a subtree's region is the
  root of the subtree's own cell.
  - A parameter read uses `elabAt_get_local` and `inv_make`.
  - A literal uses `elabAt_kLit`.
  - An infix node uses `elabAt_binOp_flex` and a rotation `elabAt_rot_flex`. The two regions are
    combined by `pair_facts`. A merge keeps the lower (left) root (`merge_invS`). Without a merge,
    both operands are `T` and the right root is dropped (`StoreInvS.restrict`).
  - A call checks each argument right after elaborating it (`elabCheckedAt_flex`,
    `check_settles`), then uses `elabAt_call` (`KTreesCallElab`) at fuel `m + 2` and makes a
    result cell holding `T`.
* `holeEvents_shaped`, `seqWith_shaped`, `elabFuncWithBody_shaped` and `elabFuncWith_shaped`: the
  statement and function layers, as in #9003. The function end checks the body's value against the
  result cell, which settles a flexible root (`checkValues_flex`), so the final store satisfies
  `StoreInv`. `funcName_ne_localName` gives the call's "not a local" premise.
* `shaped_of_reloc` and `relocInstr_dummy_wax`: located bodies. `lit_of_reloc` and
  `core_of_reloc` handle literals, and `hints_of_reloc` shows relocation forces empty hints.
* `lookup_zipIdx` and `kEnvAt_lookup`: the driver's signature lookup, by `funcName_inj`.
* `kfnElabs` and `kfnElabs_all`: the driver's per-function premise.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab

variable {t : Silmaril.Wasm.IntType}

theorem cell_range (c : KTree t) (k : Nat) : k ≤ c.cell k ∧ c.cell k < k + c.cellCount := by
  induction c generalizing k with
  | param _ => simp [KTree.cell, KTree.cellCount]
  | lit _ => cases t <;> simp [KTree.cell, KTree.cellCount, litCells]
  | bin o a b iha ihb =>
    have := iha k
    simp only [KTree.cell, KTree.cellCount]; omega
  | call j a b iha ihb => simp only [KTree.cell, KTree.cellCount]; omega

theorem litTyped_cells (t : Silmaril.Wasm.IntType) (b : BitVec t.width) (lo lop li lc : Loc)
    (k : Nat) : (litTypedOf (kLitAt t b lo lop li lc) k).info.cells = #[k + litCells t - 1] := by
  cases t <;> simp only [kLitAt, litCoreAt, litCells] <;> split <;> rfl

theorem typedAt_cells {c : KTree t} {i : Instr Loc} (h : c.Shaped i) (k : Nat) :
    (c.typedAt i k).info.cells = #[c.cell k] := by
  cases h
  case lit b lo lop li lc => exact litTyped_cells t b lo lop li lc k
  all_goals rfl

theorem shaped_kcallArg {c : KTree t} {i : Instr Loc} (h : c.Shaped i) : KCallArg i.desc := by
  cases h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  · rename_i b lo lop li lc
    cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> simp [KCallArg, Instr.desc]
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))

theorem make_agree (st : Store) (v : InferredType) :
    ∀ j, j < st.nodes.size → (st.make v).2.nodes[j]? = st.nodes[j]? := by
  intro j hj
  simp only [Store.make]
  rw [Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]

/-- The control lane declines a method call. -/
theorem control_decline_method (h : Hooks) (ia ib : Instr Loc) (m : Ident) (finfo : Loc)
    (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State) :
    ((Control.lane.run h (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run
      env).run s = .ok (none, s) := rfl

theorem elabAt_rot_cfg (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (ia ib : Instr Loc) (m : Ident)
    (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Nat) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr cd) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : s1.store.get ca = .valtype T)
    (hb : ((elabAt (configWith fr cd) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt (configWith fr cd) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb (.valtype T) }) := by
  have hcfg : (configWith fr cd).lanes =
      Control.lane :: Methods.lane :: (configWith fr cd).lanes.tail.tail := rfl
  have ha' : (((hooksOf (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n)).elabInstr ia).run env).run s = .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n)).elabInstr ib).run env).run s1 = .ok (b', s2) := hb
  rw [show elabAt (configWith fr cd) (n + 1)
      (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints) =
    elabDescWith (configWith fr cd) (elabAt (configWith fr cd) n)
      (elabCheckedAt (configWith fr cd) n)
      (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints) from rfl]
  unfold elabDescWith
  rw [hcfg]
  generalize hh : hooksOf (configWith fr cd) (elabAt (configWith fr cd) n)
    (elabCheckedAt (configWith fr cd) n) = h at ha' hb' ⊢
  have h1 := control_decline_method h ia ib m finfo fhints info hints env s
  simp only [ReaderT.run, StateT.run] at h1 ha' hb'
  rcases T with ⟨tt, tal⟩
  simp only at hT
  have hone : ∀ (x : TypedInstr) (c : Nat) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  simp only [Instr.desc, List.forIn_cons, bind, ReaderT.bind,
    StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  simp only [Methods.lane, Methods.elabLane, Methods.elabMethod, Instr.desc]
  rcases hm with hm | hm <;> rcases hT with rfl | rfl <;>
  simp [hm, ha', hb', hone _ _ _ hca, hone _ _ _ hcb, getT, hta1, hta, htb, Methods.isRefT,
    checkInt, mergeT, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, ReaderT.pure, StateT.pure, Except.pure, InferredType.isAbstract, isI32, isI64,
    List.mapM_cons, List.mapM_nil, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]

/-- `elabAt_rot_cfg` at `customDescriptors := false`. -/
theorem elabAt_rot (fr : List (String × String × Bool)) (n : Nat) (ia ib : Instr Loc) (m : Ident)
    (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Nat) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr false) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : s1.store.get ca = .valtype T)
    (hb : ((elabAt (configWith fr false) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb (.valtype T) }) :=
  elabAt_rot_cfg fr false n ia ib m finfo fhints info hints env s s1 s2 a' b' ca cb T hm hT ha hca
    hta1 hb hcb hta htb

/-- Two adjacent subtree regions: the combined exceptions, the operand types and root order. -/
theorem pair_facts (st1 st2 : Store) (base mid : Nat) (T : IValType) (ca cb : Nat)
    (hi1 : StoreInvS st1 base T [st1.find ca]) (hi2 : StoreInvS st2 mid T [st2.find cb])
    (hag2 : ∀ i, i < mid → st2.nodes[i]? = st1.nodes[i]?) (hmid : st1.nodes.size = mid)
    (hca : base ≤ ca ∧ ca < mid) (hcb : mid ≤ cb ∧ cb < st2.nodes.size) :
    StoreInvS st2 base T [st2.find ca, st2.find cb] ∧ TorFlex T (st1.get ca) ∧
      TorFlex T (st2.get ca) ∧ TorFlex T (st2.get cb) ∧ st2.find ca < st2.find cb ∧
      st2.nodes[st2.find cb]? = some (Node.root (st2.get cb)) ∧
      st2.nodes[st2.find ca]? = some (Node.root (st2.get ca)) := by
  have hfa : st1.find ca = st2.find ca :=
    find_eq_of_agree st1 st2 hi1.1 _ (by omega) (by omega) (fun j hj => (hag2 j (by omega)).symm)
  have hga : st1.get ca = st2.get ca :=
    get_prefix st1 st2 hi1.1 ca (by omega) (by omega) (fun j hj => (hag2 j (by omega)).symm)
  have hi := widenS st1 st2 base mid T _ _ (by omega) hi1 hi2 hag2
  rw [hfa] at hi
  have hTa1 := torFlex_of_invS st1 base T ca hi1 hca.1 (by omega)
  have ⟨_, hla, hra, _⟩ := find_boundsS st2 base T _ hi ca hca.1 (by omega)
  have ⟨hgb, _, hrb, _⟩ := find_boundsS st2 mid T _ hi2 cb hcb.1 hcb.2
  have hla' : (st2.find ca : Nat) ≤ (ca : Nat) := hla
  have hgb' : (mid : Nat) ≤ (st2.find cb : Nat) := hgb
  refine ⟨hi, hTa1, hga ▸ hTa1, torFlex_of_invS st2 mid T cb hi2 hcb.1 hcb.2,
    Nat.lt_of_le_of_lt hla' (Nat.lt_of_lt_of_le hca.2 hgb'), hrb, hra⟩

/-- **The dispatcher on a shaped tree.** The only flexible root left is the tree's own. -/
theorem elabAt_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    ∀ n, c.elabDepth ≤ n → ∀ s, LocalsTyped s (kVal t) → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  induction hsh with
  | param k x info hints hx =>
    intro n _ s hs hd _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype (kVal t))).2, ?_, ?_, ?_, make_agree _ _⟩
    · rw [elabAt_get_local (configWith fr false) n x info hints env s l (kVal t) hl hlt hu]
      rfl
    · simp [Store.make, KTree.cellCount]
    · exact StoreInvS.mono ((storeInvS_nil _ _ _).2 (inv_make _ _ hd)) (by simp)
  | lit b lo lop li lc =>
    intro n hn s _ hd _
    exact elabAt_kLit fr n t b lo lop li lc hn env s hd
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [KTree.callsOk, Bool.and_eq_true] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [KTree.elabDepth] at hn; omega⟩
    simp only [KTree.elabDepth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 m (by omega) s hs hd hnl
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 m (by omega) { s with store := st1 } hs1 hi1.1
      hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨hi, _, hTa, hTb, hlt, hrootb, _⟩ := pair_facts st1 st2 _ _ (kVal t) _ _ hi1 hi2 hag2
      hs1z ⟨hra.1, by omega⟩ ⟨hrb.1, by omega⟩
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    obtain ⟨st'', hrun, hP⟩ := elabAt_binOp_flex (configWith fr false) (m + 1) op ia ib info hints
      env s _ _ _ _ _ _ (kVal t) o hop hT hA (typedAt_cells ha _) hB (typedAt_cells hb _) hTa hTb
    refine ⟨st'', by rw [hrun]; rfl, ?_, ?_, ?_⟩
    · rcases hP with ⟨rfl, _, _⟩ | ⟨v, rfl, _, _⟩
      · simp only [KTree.cellCount]; omega
      · rw [(merge_nodes_size st2 _ _ v)]; simp only [KTree.cellCount]; omega
    · simp only [KTree.cell]
      rcases hP with ⟨rfl, _, hTb'⟩ | ⟨v, rfl, hv, _⟩
      · refine StoreInvS.restrict hi (fun r hr hr' w hw => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
        rcases hr with rfl | rfl
        · exact absurd rfl hr'
        · rw [hrootb] at hw; cases hw; exact hTb'
      · have hm := merge_invS st2 _ (kVal t) _ hi _ _ v hra.1 (by omega) (by omega) (by omega) hlt
          (by simp) hv
        rw [hm.2.2.2.2.1]; exact hm.1
    · rcases hP with ⟨rfl, _, _⟩ | ⟨v, rfl, hv, _⟩
      · exact hagree
      · have hm := merge_invS st2 _ (kVal t) _ hi _ _ v hra.1 (by omega) (by omega) (by omega) hlt
          (by simp) hv
        exact fun j hj => (hm.2.2.1 j hj).trans (hagree j hj)
  | rot o a b mth finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [KTree.callsOk, Bool.and_eq_true] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [KTree.elabDepth] at hn; omega⟩
    simp only [KTree.elabDepth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 m (by omega) s hs hd hnl
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 m (by omega) { s with store := st1 } hs1 hi1.1
      hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨hi, hTa1, hTa, hTb, hlt, _, _⟩ := pair_facts st1 st2 _ _ (kVal t) _ _ hi1 hi2 hag2
      hs1z ⟨hra.1, by omega⟩ ⟨hrb.1, by omega⟩
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hm' : mth.desc = "rotl" ∨ mth.desc = "rotr" := by
      rcases hrot with rfl | rfl <;> simp [hm]
    obtain ⟨v, hrun, hv, _⟩ := elabAt_rot_flex fr (m + 1) ia ib mth finfo fhints info hints env s
      { s with store := st1 } { s with store := st2 } _ _ _ _ (kVal t) hm' hT hA
      (typedAt_cells ha _) hTa1 hB (typedAt_cells hb _) hTa hTb
    have hmi := merge_invS st2 _ (kVal t) _ hi _ _ v hra.1 (by omega) (by omega) (by omega) hlt
      (by simp) hv
    refine ⟨_, by rw [hrun]; rfl, ?_, ?_, fun j hj => (hmi.2.2.1 j hj).trans (hagree j hj)⟩
    · rw [hmi.2.1]; simp only [KTree.cellCount]; omega
    · simp only [KTree.cell]; rw [hmi.2.2.2.2.1]; exact hmi.1
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by simp only [KTree.elabDepth] at hn; omega⟩
    simp only [KTree.elabDepth] at hn
    have hra := cell_range a s.store.nodes.size
    -- the first argument, then its check
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1.2 m (by omega) s hs hd hnl
    have hTa := torFlex_of_invS st1 _ (kVal t) _ hi1 hra.1 (by omega)
    have hA' := elabCheckedAt_flex fr (m + 1) (kVal t) hT ia env s { s with store := st1 } _ _
      (shaped_kcallArg ha) hA (typedAt_cells ha _) hTa
    obtain ⟨hi1', hs1z', hag1'⟩ := check_settles st1 _ (kVal t) _ hi1 hra.1 (by omega)
    generalize hst1 : (if st1.get (a.cell s.store.nodes.size) = .valtype (kVal t) then st1
      else st1.set (a.cell s.store.nodes.size) (.valtype (kVal t))) = st1' at hA' hi1' hs1z' hag1'
    simp only at hA'
    have hd1 : StoreDesc st1' := hi1'.1
    have hag1'' : ∀ i, i < s.store.nodes.size → st1'.nodes[i]? = s.store.nodes[i]? :=
      fun i hi => (hag1' i hi).trans (hag1 i hi)
    have hs1 := LocalsTyped.transfer hs hd st1' (by omega) hag1''
    -- the second argument, then its check
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 m (by omega) { s with store := st1' } hs1 hd1
      hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z', hs1z] at hB hs2z hi2 hag2
    have hTb := torFlex_of_invS st2 _ (kVal t) _ hi2 hrb.1 (by omega)
    have hB' := elabCheckedAt_flex fr (m + 1) (kVal t) hT ib env { s with store := st1' }
      { s with store := st2 } _ _ (shaped_kcallArg hb) hB (typedAt_cells hb _) hTb
    obtain ⟨hi2', hs2z', hag2'⟩ := check_settles st2 _ (kVal t) _ hi2 hrb.1 (by omega)
    generalize hst2 : (if st2.get (b.cell (s.store.nodes.size + a.cellCount)) = .valtype (kVal t)
      then st2 else st2.set (b.cell (s.store.nodes.size + a.cellCount)) (.valtype (kVal t))) = st2'
      at hB' hi2' hs2z' hag2'
    simp only at hB'
    -- the call
    have hcall := elabAt_call fr (m + 1 + 1) f cinfo chints ia ib info hints env s
      { s with store := st1' } { s with store := st2' } t _ _ (by rw [hf]; exact hnl j)
      (by rw [hf]; exact hsig j hc.1.1) htg hA' hB'
      (Param.KTreesCallElab.KCallArg.not_labelled (shaped_kcallArg ha))
      (Param.KTreesCallElab.KCallArg.not_labelled (shaped_kcallArg hb))
    have hagree2 : ∀ i, i < s.store.nodes.size + a.cellCount → st2'.nodes[i]? = st1'.nodes[i]? :=
      fun i hi => (hag2' i hi).trans (hag2 i (by omega))
    have hi12 := widenS st1' st2' _ _ (kVal t) [] [] (by omega) hi1' hi2' hagree2
    have hmk := make_invS st2' _ (kVal t) _ hi12 (.valtype (kVal t)) (Or.inl rfl)
    refine ⟨(st2'.make (.valtype (kVal t))).2, ?_, ?_, ?_, ?_⟩
    · rw [hcall]; simp only [KTree.typedAt, hs2z', hs2z, annot]
    · simp only [make_size, KTree.cellCount, hs2z', hs2z]; omega
    · refine StoreInvS.restrict hmk (fun r hr _ w hw => ?_)
      simp only [List.append_nil, List.mem_singleton] at hr; subst hr
      simp [Store.make] at hw; exact hw.symm
    · intro i hi
      rw [make_agree st2' _ i (by omega)]
      exact (hagree2 i (by omega)).trans (hag1'' i hi)

theorem holeEvents_shaped {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) :
    (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | param k x info hints hx =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  | lit b lo lop li lc =>
    have hint : ∀ (s : String) (l : Loc) (h : Hints),
        holeEvents (.mk (.int s) l h) = [(false, l)] := by
      intro s l h; rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix,
        holeEvents.children]
    have hneg : ∀ (s : String) (op : Located UnOp) (l l' : Loc) (h h' : Hints),
        holeEvents (.mk (.unOp op (.mk (.int s) l' h')) l h) = [(false, l'), (false, l)] := by
      intro s op l l' h h'; rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix,
        holeEvents.children, hint]
    cases t <;> simp only [kLitAt, litCoreAt] <;> split
    all_goals
      rw [holeEvents_eq]
      simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, hint, hneg]
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]
  | rot o a b mth finfo fhints ia ib info hints hrot hm ha hb iha ihb =>
    have hf' : holeEvents (.mk (.structGet ia mth) finfo fhints) =
        holeEvents ia ++ [(false, finfo)] := by
      rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
    rw [holeEvents_eq]
    simp [hf', Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    have hf' : holeEvents (.mk (.get f) cinfo chints) = [(false, cinfo)] := by
      rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
    rw [holeEvents_eq]
    simp [hf', Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append,
      iha, ihb]

/-- Production `elabWith` runs on the body `i` as `c.typedAt` (`elabAt_shaped`'s conclusion), from
every state with typed parameters, no descending links and no local named `f_j`. -/
def BodyRuns (fr : List (String × String × Bool)) (env : ModuleEnv) (c : KTree t)
    (i : Instr Loc) : Prop :=
  ∀ s, LocalsTyped s (kVal t) → StoreDesc s.store →
    (∀ j, s.locals.lookup (Convert.funcName j) = none) →
    ∃ st', ((elabWith (configWith fr false) i).run env).run s =
        .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]?

/-- `BodyRuns` below the production dispatch cap. -/
theorem bodyRuns_of_depth (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (hd : c.elabDepth ≤ 99999) : BodyRuns fr env c i :=
  fun s hs hds hnl => elabAt_shaped fr env ws hsig hsh hc 99999 hd s hs hds hnl

theorem seqWith_shaped_of (fr : List (String × String × Bool)) (env : ModuleEnv)
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hrun : BodyRuns fr env c i)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s (kVal t)) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none) :
    ∃ st', ((seqWith (elabWith (configWith fr false)) [i] tr).run env).run s =
        .ok (([c.typedAt i s.store.nodes.size], #[c.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ :=
    hrun { s with reachable := true, holes := [], blockArgs := #[] } hs hds hnl
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_single (elabWith (configWith fr false)) i tr env s _ _ (c.cell s.store.nodes.size)
    (holeEvents_shaped hsh) ?_ ?_ ?_ ?_ hrun (typedAt_cells hsh _) rfl rfl]
  all_goals cases hsh
  all_goals first
    | rfl
    | (cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> rfl)

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry in
theorem elabFuncWithBody_shaped_of (fr : List (String × String × Bool)) (env : ModuleEnv)
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hrun : BodyRuns fr env c i)
    (loc : Loc) (r : Nat) (s : State)
    (hs : LocalsTyped s (kVal t)) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none)
    (hr : s.store.get r = .valtype (kVal t)) :
    ∃ s', ((elabFuncWithBody (configWith fr false) [Convert.numType (.int t)] [i] loc none
        #[r]).run env).run s =
      .ok ([c.typedAt i s.store.nodes.size], s') ∧
      s'.store.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInv s'.store s.store.nodes.size (kVal t) ∧
      ∀ j, j < s.store.nodes.size → s'.store.nodes[j]? = s.store.nodes[j]? := by
  let L : LabelInfo := ⟨none, some #[r], [], false⟩
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_shaped_of fr env hsh hrun
    (some (kVal t, elabCheckedWith (configWith fr false))) { s with labels := L :: s.labels } hs
    hds hnl
  simp only at hsz hinv hag
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf]
  simp only [ReaderT.run, StateT.run] at hseq
  have hres := resolveValType_int loc t env s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map,
    hres, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, Except.pure, Option.map, ReaderT.run,
    StateT.run]
  rw [hseq]
  have hret : ∀ b,
      retagLastBlock [c.typedAt i s.store.nodes.size] #[c.cell s.store.nodes.size] b #[r]
      = false := by
    intro b; simp [retagLastBlock, divergentInferredBlock, typedAt_cells hsh]
  have hrlt := lt_size_of_get s.store r _ hr
  have hr' : st'.get r = .valtype (kVal t) := by
    rw [← get_prefix s.store st' hds r hrlt
      (Nat.lt_of_lt_of_le hrlt (by omega)) (fun i hi => (hag i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hr
  have hcr := cell_range c s.store.nodes.size
  have hTv := torFlex_of_invS st' _ (kVal t) _ hinv hcr.1 (by omega)
  obtain ⟨hset, hsz', hag'⟩ := check_settles st' _ (kVal t) _ hinv hcr.1 (by omega)
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  let σ : State :=
    { s with store := st', labels := s.labels,
             uninit := s.uninit ++ List.filter (fun x => decide (x ∉ s.uninit)) s.uninit,
             seqUninit := s.uninit, reachable := true, blockArgs := #[] }
  by_cases hT' : st'.get (c.cell s.store.nodes.size) = .valtype (kVal t)
  · have hcv := checkValues_num (hooksOf (configWith fr false) (elabWith (configWith fr false))
      (elabCheckedWith (configWith fr false))) loc (c.cell s.store.nodes.size) r env σ
      _ none none (numType_int t) hr' hT'
    simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
    rw [hcv]
    simp only [hT', ↓reduceIte] at hset hsz' hag'
    refine ⟨_, rfl, hsz, (storeInvS_nil _ _ _).1 hset, hag⟩
  · have hflex : FlexInt (st'.get (c.cell s.store.nodes.size)) := hTv.resolve_left hT'
    have hcv := checkValues_flex (hooksOf (configWith fr false) (elabWith (configWith fr false))
      (elabCheckedWith (configWith fr false))) loc (c.cell s.store.nodes.size) r (kVal t)
      (numType_int t) env σ hr' hflex
    simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
    rw [hcv]
    simp only [hT', ↓reduceIte] at hset hsz' hag'
    refine ⟨_, rfl, by simp only; rw [hsz', hsz], (storeInvS_nil _ _ _).1 hset,
      fun j hj => (hag' j hj).trans (hag j hj)⟩

theorem funcName_ne_localName (j k : Nat) : Convert.funcName j ≠ Convert.localName k := by
  intro h
  have h1 := congrArg (fun s => s.toList.head?) h
  simp [Convert.funcName, Convert.localName, String.toList_append] at h1
  revert h1
  generalize Nat.toDigits 10 j = A
  generalize Nat.toDigits 10 k = B
  intro h1
  change (['f', '_'] ++ A).head? = (['x', '_'] ++ B).head? at h1
  simp at h1

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry in
/-- **The function entry**, from `BodyRuns`. -/
theorem elabFuncWith_shaped_of (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hrun : BodyRuns fr fenv c i) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([c.typedAt i 3], st) ∧
      st.nodes.size = 3 + c.cellCount ∧ StoreInv st 3 (kVal t) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal t))) := by
  have hres := fun l s => resolveValType_int l t fenv s
  simp only [ReaderT.run, StateT.run] at hres
  simp only [Elab.run, elabFuncWith, withScope, List.forIn_cons, List.forIn_nil, List.mapM_cons,
    List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hres, fresh, bindLocal, get,
    getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, Store.make]
  simp only [Array.size_push, Array.size_empty, Nat.zero_add, Nat.reduceAdd]
  let v : InferredType := .valtype (kVal t)
  let S0 : State :=
    { store := { nodes := ((#[].push (Node.root v)).push (Node.root v)).push (Node.root v) },
      locals := [(x1.desc,
                    { cell := 1, decl := x1.loc }),
                 (x0.desc,
                    { cell := 0, decl := x0.loc })],
      returns := #[2] }
  have hget : ∀ i : Nat, i < 3 → S0.store.get i = v := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hS : LocalsTyped S0 (kVal t) := by
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact ⟨⟨0, x0.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, x1.loc⟩,
        by simp [S0, hx0, hx1, localName_zero, localName_one],
        hget 1 (by decide), by simp [S0]⟩
    · omega
  have hD : StoreDesc S0.store := by
    intro c d h
    have hc := lt_of_getElem?_some h
    simp only [S0, Array.size_push, Array.size_empty] at hc
    rcases c with _ | _ | _ | c
    · simp [S0] at h
    · simp [S0] at h
    · simp [S0] at h
    · exact absurd hc (Nat.not_lt.mpr (Nat.le_add_left 3 c))
  have hN : ∀ j, S0.locals.lookup (Convert.funcName j) = none := by
    intro j
    have h0 := funcName_ne_localName j 0
    have h1 := funcName_ne_localName j 1
    have h0' : (Convert.funcName j == Convert.localName 0) = false := by simpa using h0
    have h1' : (Convert.funcName j == Convert.localName 1) = false := by simpa using h1
    simp only [S0, List.lookup, hx0, hx1, h0', h1']
  obtain ⟨s', hbody, hsz, hinv, hag⟩ :=
    elabFuncWithBody_shaped_of fr fenv hsh hrun loc 2 S0 hS hD hN (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  have h3 : S0.store.nodes.size = 3 := rfl
  rw [hbody]
  refine ⟨_, rfl, by rw [hsz, h3], h3 ▸ hinv, fun j hj => ?_⟩
  rw [hag j (by rw [h3]; exact hj)]
  rcases j with _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · exact absurd hj (Nat.not_lt.mpr (Nat.le_add_left 3 j))

theorem hints_of_reloc {l : Loc} {h : Hints} (e : relocHints l h = relocHints l {}) : h = {} := by
  rcases h with ⟨b, f, tg⟩
  simp only [relocHints, Option.map_none] at e
  simp only [Hints.mk.injEq, Option.map_eq_none_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rfl

theorem core_of_reloc (l : Loc) (z : Int) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (signed (decide (z < 0)) (.int (toString z.natAbs)))) :
    ∃ lo lop li, i = litCoreAt z lo lop li := by
  obtain ⟨d, info, hints⟩ := i
  by_cases hz : z < 0
  · simp only [signed, hz, decide_true, ↓reduceIte] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i op a
    obtain ⟨⟨hop, ha⟩, hh⟩ := h
    obtain ⟨ad, ali, ah⟩ := a
    cases ad <;> simp [relocInstr, relocDesc] at ha
    obtain ⟨rfl, hah⟩ := ha
    obtain ⟨od, ol⟩ := op
    simp only [relocLocated, Convert.L, Located.noLoc, Located.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine ⟨info, ol, ali, ?_⟩
    rw [hints_of_reloc hh, hints_of_reloc hah]
    simp [litCoreAt, hz]
  · simp only [signed, hz, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    obtain ⟨rfl, hh⟩ := h
    refine ⟨info, info, info, ?_⟩
    rw [hints_of_reloc hh]
    simp [litCoreAt, hz]

theorem lit_of_reloc (l : Loc) (b : BitVec t.width) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (litWax t b)) :
    ∃ lo lop li lc, i = kLitAt t b lo lop li lc := by
  cases t with
  | i32 =>
    obtain ⟨lo, lop, li, rfl⟩ := core_of_reloc l b.toInt i h
    exact ⟨lo, lop, li, lo, rfl⟩
  | i64 =>
    obtain ⟨d, info, hints⟩ := i
    simp only [litWax, ascribed] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i v typ
    obtain ⟨⟨hv, htyp⟩, hh⟩ := h
    obtain ⟨lo, lop, li, rfl⟩ := core_of_reloc l b.toInt v hv
    cases typ <;> simp [relocCastType] at htyp
    rename_i vt
    cases vt <;> simp [relocValType] at htyp
    refine ⟨lo, lop, li, info, ?_⟩
    rw [hints_of_reloc hh]
    rfl

theorem shaped_of_reloc (l : Loc) (c : KTree t) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l c.wax) : c.Shaped i := by
  induction c generalizing i with
  | param k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .param k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | lit b =>
    obtain ⟨lo, lop, li, lc, rfl⟩ := lit_of_reloc l b i h
    exact .lit b lo lop li lc
  | bin o a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    by_cases hr : o = .rotl ∨ o = .rotr
    · have hbody : (KTree.bin o a b).wax =
          Convert.method (if o == .rotl then "rotl" else "rotr") a.wax [b.wax] := by
        rcases hr with rfl | rfl <;> rfl
      rw [hbody] at h
      cases d <;> simp [relocInstr, relocDesc, Convert.method, Convert.mk, Instr.noLoc,
        Instr.ofDesc] at h
      rename_i callee args
      obtain ⟨⟨hcal, hargs⟩, hh⟩ := h
      obtain ⟨cd, finfo, fhints⟩ := callee
      cases cd <;> simp [relocInstr, relocDesc] at hcal
      rename_i recv m
      rcases args with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> simp [relocInstrs] at hargs
      exact .rot o a b m finfo fhints recv ib info hints hr
        (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hcal.1.2)
        (iha recv hcal.1.1) (ihb ib hargs)
    have h1 : o ≠ .rotl := fun e => hr (Or.inl e)
    have h2 : o ≠ .rotr := fun e => hr (Or.inr e)
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (cases d <;> simp [relocInstr, relocDesc, KTree.wax, binBody, Convert.intBinOp, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ia h.1.2.1)
         (ihb ib h.1.2.2))
  | call j a b iha ihb =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i callee args
    obtain ⟨⟨hcal, hargs⟩, hh⟩ := h
    obtain ⟨cd, cinfo, chints⟩ := callee
    cases cd <;> simp [relocInstr, relocDesc] at hcal
    rename_i f
    have htg : hints.targets = none := by
      have := congrArg Hints.targets hh
      simp only [relocHints, Option.map_none] at this
      exact Option.map_eq_none_iff.mp this
    rcases args with _ | ⟨ia, _ | ⟨ib, _ | ⟨_, _⟩⟩⟩ <;> simp [relocInstrs] at hargs
    exact .call j a b f cinfo chints ia ib info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hcal.1) htg
      (iha ia hargs.1) (ihb ib hargs.2)

theorem relocInstr_dummy_wax (c : KTree t) :
    relocInstr Loc.dummy c.wax = c.wax := by
  have hh : relocHints Loc.dummy ({} : Hints) = {} := rfl
  induction c with
  | param k =>
    simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, hh, relocIdent,
      Convert.ident, Convert.L, Located.noLoc]
  | lit b =>
    cases t <;> simp only [KTree.wax, litWax, signed, ascribed] <;> split <;>
      simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc, hh, relocLocated,
        Convert.L, Located.noLoc, relocCastType, relocValType]
  | bin o a b iha ihb =>
    cases o <;>
      simp [relocInstr, relocDesc, KTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
        Instr.ofDesc, hh, relocLocated, Convert.L, Located.noLoc, iha, ihb, Convert.method,
        relocInstrs, relocIdent, Convert.ident]
  | call j a b iha ihb =>
    simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, hh, relocIdent,
      Convert.ident, Convert.L, Located.noLoc, relocInstrs, iha, ihb]

theorem lookup_zipIdx (fs : List (String × KFn)) (k m : Nat) :
    ((fs.zipIdx k).map fun x => (Convert.funcName x.2, kSig x.1.2.1)).lookup (Convert.funcName m) =
      if k ≤ m then ((fs.map (·.2.1))[m - k]?).map kSig else none := by
  induction fs generalizing k with
  | nil => simp
  | cons p fs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons, ih (k + 1)]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hne : (Convert.funcName m == Convert.funcName k) = false := by
        simpa using fun h => hkm (funcName_inj h).symm
      rw [hne]
      by_cases hle : k ≤ m
      · have h1 : k + 1 ≤ m := by omega
        obtain ⟨d, rfl⟩ : ∃ d, m = k + 1 + d := ⟨m - (k + 1), by omega⟩
        simp [h1, show k + 1 + d - k = d + 1 by omega]
        omega
      · simp [hle, show ¬ k + 1 ≤ m by omega]

theorem kEnvAt_lookup (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)
    (hlen : Ls.length = fs.length) (j : Nat) (t : Silmaril.Wasm.IntType)
    (h : (fs.map (·.2.1))[j]? = some t) :
    ({ kEnvAt fs T0 T1 Ls with globals := [] } : ModuleEnv).functions.lookup
      (Convert.funcName j) = some (kSig t) := by
  simp only [kEnvAt_functions_eq fs T0 T1 Ls hlen]
  rw [lookup_zipIdx fs 0 j]
  simp [h]

/-- **Function `i`'s located field elaborates** in the driver's environment, from `BodyRuns`. -/
theorem kfnElabs_of (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs)
    (hrun : ∀ ib, f.2.Shaped ib → BodyRuns fr { kEnvAt fs T0 T1 Ls with globals := [] } f.2 ib)
    (hbody : relocInstrs Loc.dummy L.body = [f.2.wax]) :
    ∃ ib st, L.body = [ib] ∧ f.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) i f name L [f.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + f.2.cellCount ∧ StoreInv st 3 (kVal f.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal f.1))) := by
  obtain ⟨t, c⟩ := f
  rcases hL : L.body with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> rw [hL] at hbody <;>
    simp [relocInstrs] at hbody
  have hsh : c.Shaped ib :=
    shaped_of_reloc Loc.dummy c ib (by rw [hbody, relocInstr_dummy_wax c])
  obtain ⟨st, hres, hsz, hinv, hroots⟩ := elabFuncWith_shaped_of fr
    { kEnvAt fs T0 T1 Ls with globals := [] } hsh (hrun ib hsh) L.field
    ⟨Convert.localName 0, L.x0⟩ ⟨Convert.localName 1, L.x1⟩ rfl rfl
  refine ⟨ib, st, rfl, hsh, ?_, hsz, hinv, hroots⟩
  simp only [KFnElabs, kfnAt, hL]
  exact hres

theorem mem_zip_of_mem_zipIdx_zip {α β : Type} (fs : List α) (Ls : List β) (k : Nat)
    (y : (α × Nat) × β) (hy : y ∈ (fs.zipIdx k).zip Ls) : (y.1.1, y.2) ∈ fs.zip Ls := by
  induction fs generalizing Ls k with
  | nil => simp at hy
  | cons p fs ih =>
    cases Ls with
    | nil => simp at hy
    | cons L Ls =>
      simp only [List.zipIdx_cons, List.zip_cons_cons, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (ih Ls (k + 1) hy)

/-- **Every function field elaborates**, given plain trees and `BodyRuns` for each body. -/
theorem kfnElabs_all_of (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hB : BodiesOk fs Ls)
    (hrun : ∀ p ∈ fs, ∀ ib, p.2.2.Shaped ib →
      BodyRuns fr { kEnvAt fs T0 T1 Ls with globals := [] } p.2.2 ib) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) := by
  intro y hy
  have hz := mem_zip_of_mem_zipIdx_zip fs Ls 0 y hy
  have hmem : y.1.1 ∈ fs := (List.of_mem_zip hz).1
  exact kfnElabs_of fr fs T0 T1 Ls y.1.2 y.1.1.2 y.1.1.1 y.2 (hrun _ hmem) (hB _ hz)

/-- A member's tree has its calls in range. -/
theorem callsOk_of_mem {fs : List (String × KFn)} (hcalls : callsOk fs = true) {p : String × KFn}
    (hp : p ∈ fs) : p.2.2.callsOk (fs.map (·.2.1)) = true := by
  simp only [callsOk, List.all_eq_true] at hcalls
  exact hcalls _ hp

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry in
/-- **The function entry**, below the production dispatch cap. -/
theorem elabFuncWith_shaped (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (hd : c.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([c.typedAt i 3], st) ∧
      st.nodes.size = 3 + c.cellCount ∧ StoreInv st 3 (kVal t) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal t))) :=
  elabFuncWith_shaped_of fr fenv hsh (bodyRuns_of_depth fr fenv ws hsig hsh hc hd) loc x0 x1 hx0
    hx1

/-- **Function `i`'s located field elaborates**, below the production dispatch cap. -/
theorem kfnElabs (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (hcalls : f.2.callsOk (fs.map (·.2.1)) = true)
    (hd : f.2.elabDepth ≤ 99999)
    (hbody : relocInstrs Loc.dummy L.body = [f.2.wax]) :
    ∃ ib st, L.body = [ib] ∧ f.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) i f name L [f.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + f.2.cellCount ∧ StoreInv st 3 (kVal f.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal f.1))) :=
  kfnElabs_of fr fs T0 T1 Ls i f name L (fun _ hsh => bodyRuns_of_depth fr _ (fs.map (·.2.1))
    (fun j h => kEnvAt_lookup fs T0 T1 Ls hlen j f.1 h) hsh hcalls hd) hbody

/-- **Every function field elaborates**, given `callsOk`, plain trees and the fuel bound. -/
theorem kfnElabs_all (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (hB : BodiesOk fs Ls)
    (hcalls : callsOk fs = true) (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  kfnElabs_all_of fr fs T0 T1 Ls hB fun p hp _ hsh => bodyRuns_of_depth fr _ (fs.map (·.2.1))
    (fun j h => kEnvAt_lookup fs T0 T1 Ls hlen j p.2.1 h) hsh (callsOk_of_mem hcalls hp) (hd p hp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab
