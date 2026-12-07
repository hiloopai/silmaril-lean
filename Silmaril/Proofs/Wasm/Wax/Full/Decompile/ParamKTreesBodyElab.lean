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

@[expose] public section

/-! # Proofs: production elaboration of located literal-free `KTree` bodies

* `elabAt_shaped`: induction on `KTree.Shaped`, following #9003's `elabAt_shaped`.
  - A parameter read uses `elabAt_get_local`.
  - An infix node uses `elabAt_binOp_num` or `elabAt_binOp_int`, with `merge_inv`.
  - A rotation uses `elabAt_rot`. The control lane declines it (`control_decline_method`), and
    `Methods.elabMethod` is unfolded: receiver, argument, then `checkInt`'s merge, with
    `merge_inv`.
  - A call uses `elabAt_call_settled` (`KTreesCallElab`). Fuel `m + 2` covers both arguments at
    fuel `m`, and the arguments' cell types come from `find_bounds`.
  - Store regions compose by `inv_widen`; the call's result cell by `inv_make`.
* `holeEvents_shaped`, `seqWith_shaped`, `elabFuncWithBody_shaped` and `elabFuncWith_shaped`: the
  statement and function layers. They are #9003's, with `funcName_ne_localName` added for the
  call's "not a local" premise.
* `shaped_of_reloc` and `relocInstr_dummy_wax`: located bodies.
* `lookup_zipIdx` and `kEnvAt_lookup`: the driver's signature lookup, by `funcName_inj`.
* `kfnElabs` and `kfnElabs_all`: the driver's per-function premise.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : Silmaril.Wasm.IntType}

theorem cell_range (c : KTree t) (k : Nat) : k ≤ c.cell k ∧ c.cell k < k + c.cellCount := by
  induction c generalizing k with
  | param _ => simp [KTree.cell, KTree.cellCount]
  | lit _ => cases t <;> simp [KTree.cell, KTree.cellCount, litCells]
  | bin o a b iha ihb =>
    have := iha k
    simp only [KTree.cell, KTree.cellCount]; omega
  | call j a b iha ihb => simp only [KTree.cell, KTree.cellCount]; omega

theorem typedAt_cells {c : KTree t} {i : Instr Loc} (h : c.Shaped i) (k : Nat) :
    (c.typedAt i k).info.cells = #[c.cell k] := by
  cases h <;> rfl

theorem shaped_kcallArg {c : KTree t} {i : Instr Loc} (h : c.Shaped i) : KCallArg i.desc := by
  cases h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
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

theorem elabAt_rot (fr : List (String × String × Bool)) (n : Nat) (ia ib : Instr Loc) (m : Ident)
    (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Cell) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr false) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : s1.store.get ca = .valtype T)
    (hb : ((elabAt (configWith fr false) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype T) (htb : s2.store.get cb = .valtype T) :
    ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb (.valtype T) }) := by
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  have ha' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabInstr ia).run env).run s = .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabInstr ib).run env).run s1 = .ok (b', s2) := hb
  generalize hh : hooksOf (configWith fr false) (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) = h at ha' hb'
  have h1 := control_decline_method h ia ib m finfo fhints info hints env s
  simp only [ReaderT.run, StateT.run] at h1 ha' hb'
  rcases T with ⟨tt, tal⟩
  simp only at hT
  have hone : ∀ (x : TypedInstr) (c : Cell) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  simp only [elabAt, elabDescWith, Instr.desc, hcfg, hh, List.forIn_cons, bind, ReaderT.bind,
    StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  simp only [Methods.lane, Methods.elabLane, Methods.elabMethod, Instr.desc]
  rcases hm with hm | hm <;> rcases hT with rfl | rfl <;>
  simp [hm, ha', hb', hone _ _ _ hca, hone _ _ _ hcb, getT, hta1, hta, htb, Methods.isRefT,
    checkInt, mergeT, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, ReaderT.pure, StateT.pure, Except.pure, InferredType.isAbstract, isI32, isI64,
    List.mapM_cons, List.mapM_nil, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]

/-- **The dispatcher on a shaped literal-free tree.** -/
theorem elabAt_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    ∀ n, c.elabDepth ≤ n → ∀ s, LocalsTyped s (kVal t) → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInv st' s.store.nodes.size (kVal t) ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  induction hsh with
  | param k x info hints hx =>
    intro n _ s hs hd _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype (kVal t))).2, ?_, ?_, inv_make _ _ hd, make_agree _ _⟩
    · rw [elabAt_get_local (configWith fr false) n x info hints env s l (kVal t) hl hlt hu]
      rfl
    · simp [Store.make, KTree.cellCount]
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
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cellCount))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hca := typedAt_cells ha s.store.nodes.size
    have hcb := typedAt_cells hb (s.store.nodes.size + a.cellCount)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cellCount)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cellCount)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have num := fun (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) =>
      elabAt_binOp_num (configWith fr false) (m + 1) op ia ib info hints env s _ _ _ _ _ _ _ hop
        hT hA hca hB hcb hta htb
    have int := fun (hop : IntCheckOp op.desc) =>
      elabAt_binOp_int (configWith fr false) (m + 1) op ia ib info hints env s _ _ _ _ _ _ _ hop
        hT hA hca hB hcb hta htb
    simp only [KTree.typedAt, KTree.cellCount]
    cases o <;> simp [Convert.intBinOp] at hop
    all_goals first
      | (refine ⟨_, int ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
         · rw [← hop]; trivial
         · rw [hmi.2.1]; omega)
      | exact ⟨st2, num (by simp [← hop]), by omega, hi12, hagree⟩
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
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    have hta1 := (find_bounds st1 _ _ hi1 (a.cell s.store.nodes.size) hra.1 (by omega)).2.2
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ _ hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cellCount))
      hrb.1 (by omega)
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.cellCount)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size _ hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.cellCount)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have hm' : mth.desc = "rotl" ∨ mth.desc = "rotr" := by
      rcases hrot with rfl | rfl <;> simp [hm]
    have hrun := elabAt_rot fr (m + 1) ia ib mth finfo fhints info hints env s
      { s with store := st1 } { s with store := st2 } _ _ _ _ (kVal t) hm' hT hA
      (typedAt_cells ha _) hta1 hB (typedAt_cells hb _) hta htb
    refine ⟨_, ?_, ?_, hmi.1, fun j hj => (hmi.2.2 j hj).trans (hagree j hj)⟩
    · rw [hrun]; rfl
    · simp only [KTree.cellCount]; rw [hmi.2.1]; omega
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by simp only [KTree.elabDepth] at hn; omega⟩
    simp only [KTree.elabDepth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1.2 m (by omega) s hs hd hnl
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 m (by omega) { s with store := st1 } hs1
      hi1.1 hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ _ (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    have hta1 := (find_bounds st1 _ _ hi1 (a.cell s.store.nodes.size) hra.1 (by omega)).2.2
    have htb := (find_bounds st2 _ _ hi2 (b.cell (s.store.nodes.size + a.cellCount)) hrb.1
      (by omega)).2.2
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    have hcall := elabAt_call_settled fr (m + 1) f cinfo chints ia ib info hints env s
      { s with store := st1 } { s with store := st2 } t _ _ _ _
      (by rw [hf]; exact hnl j) (by rw [hf]; exact hsig j hc.1.1) htg
      (shaped_kcallArg ha) (shaped_kcallArg hb) hA (typedAt_cells ha _) hta1 hB
      (typedAt_cells hb _) htb
    have hmk := inv_make st2 (kVal t) hi2.1
    rw [hs2z] at hmk
    refine ⟨(st2.make (.valtype (kVal t))).2, ?_, ?_, ?_, ?_⟩
    · rw [hcall, hs2z]; rfl
    · simp [Store.make, KTree.cellCount, hs2z]; omega
    · exact inv_widen st2 _ _ _ _ (by omega) hi12 hmk (fun j hj => make_agree st2 _ j (by omega))
    · intro j hj
      rw [make_agree st2 _ j (by omega)]
      exact hagree j hj

theorem holeEvents_shaped {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) :
    (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | param k x info hints hx =>
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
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

theorem seqWith_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (hd : c.elabDepth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s (kVal t)) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none) :
    ∃ st', ((seqWith (elabWith (configWith fr false)) [i] tr).run env).run s =
        .ok (([c.typedAt i s.store.nodes.size], #[c.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + c.cellCount ∧
      StoreInv st' s.store.nodes.size (kVal t) ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped fr env ws hsig hsh hc 99999 hd
    { s with reachable := true, holes := [], blockArgs := #[] } hs hds hnl
  refine ⟨st', ?_, hsz, hinv, hag⟩
  rw [seqWith_single (elabWith (configWith fr false)) i tr env s _ _ (c.cell s.store.nodes.size)
    (holeEvents_shaped hsh) ?_ ?_ ?_ ?_ hrun (typedAt_cells hsh _) rfl rfl]
  all_goals cases hsh <;> rfl

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry in
theorem elabFuncWithBody_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (hd : c.elabDepth ≤ 99999) (loc : Loc) (r : Cell) (s : State)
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
  obtain ⟨st', hseq, hsz, hinv, hag⟩ := seqWith_shaped fr env ws hsig hsh hc hd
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
  have hv := (find_bounds st' s.store.nodes.size _ hinv (c.cell s.store.nodes.size)
    (cell_range c _).1 (by have := (cell_range c s.store.nodes.size).2; omega)).2.2
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  have hcv := checkValues_num (hooksOf (configWith fr false) (elabWith (configWith fr false))
    (elabCheckedWith (configWith fr false))) loc (c.cell s.store.nodes.size) r env
    { s with store := st', labels := s.labels,
             uninit := s.uninit ++ List.filter (fun x => decide (x ∉ s.uninit)) s.uninit,
             seqUninit := s.uninit, reachable := true, blockArgs := #[] }
    _ none none (numType_int t) hr' hv
  simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
  rw [hcv]
  exact ⟨_, rfl, hsz, hinv, hag⟩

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
/-- **The function entry.** -/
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
    elabFuncWithBody_shaped fr fenv ws hsig hsh hc hd loc 2 S0 hS hD hN (hget 2 (by decide))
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

theorem shaped_of_reloc (l : Loc) (c : KTree t) (hp : c.Plain) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l c.wax) : c.Shaped i := by
  induction c generalizing i with
  | param k =>
    obtain ⟨d, info, hints⟩ := i
    cases d <;> simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i x
    exact .param k x info hints
      (by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using h.1)
  | lit b => exact absurd hp id
  | bin o a b iha ihb =>
    obtain ⟨ha, hb⟩ := hp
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
        (iha ha recv hcal.1.1) (ihb hb ib hargs)
    have h1 : o ≠ .rotl := fun e => hr (Or.inl e)
    have h2 : o ≠ .rotr := fun e => hr (Or.inr e)
    cases o <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
      (cases d <;> simp [relocInstr, relocDesc, KTree.wax, binBody, Convert.intBinOp, Convert.mk,
        Instr.noLoc, Instr.ofDesc] at h) <;>
      (rename_i op ia ib
       have hop := congrArg Located.desc h.1.1
       simp only [relocLocated, Convert.L, Located.noLoc] at hop
       exact .bin _ a b op ia ib info hints (by rw [hop]; rfl) (iha ha ia h.1.2.1)
         (ihb hb ib h.1.2.2))
  | call j a b iha ihb =>
    obtain ⟨ha, hb⟩ := hp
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
      (iha ha ia hargs.1) (ihb hb ib hargs.2)

theorem relocInstr_dummy_wax (c : KTree t) (hp : c.Plain) :
    relocInstr Loc.dummy c.wax = c.wax := by
  have hh : relocHints Loc.dummy ({} : Hints) = {} := rfl
  induction c with
  | param k =>
    simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, hh, relocIdent,
      Convert.ident, Convert.L, Located.noLoc]
  | lit b => exact absurd hp id
  | bin o a b iha ihb =>
    obtain ⟨ha, hb⟩ := hp
    cases o <;>
      simp [relocInstr, relocDesc, KTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
        Instr.ofDesc, hh, relocLocated, Convert.L, Located.noLoc, iha ha, ihb hb, Convert.method,
        relocInstrs, relocIdent, Convert.ident]
  | call j a b iha ihb =>
    obtain ⟨ha, hb⟩ := hp
    simp [relocInstr, relocDesc, KTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, hh, relocIdent,
      Convert.ident, Convert.L, Located.noLoc, relocInstrs, iha ha, ihb hb]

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

/-- **Function `i`'s located field elaborates**, in the driver's environment. -/
theorem kfnElabs (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (i : Nat) (f : KFn)
    (name : String) (L : KFnLocs) (hcalls : f.2.callsOk (fs.map (·.2.1)) = true)
    (hp : f.2.Plain) (hd : f.2.elabDepth ≤ 99999)
    (hbody : relocInstrs Loc.dummy L.body = [f.2.wax]) :
    ∃ ib st, L.body = [ib] ∧ f.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) i f name L [f.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + f.2.cellCount ∧ StoreInv st 3 (kVal f.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal f.1))) := by
  obtain ⟨t, c⟩ := f
  rcases hL : L.body with _ | ⟨ib, _ | ⟨_, _⟩⟩ <;> rw [hL] at hbody <;>
    simp [relocInstrs] at hbody
  have hsh : c.Shaped ib :=
    shaped_of_reloc Loc.dummy c hp ib (by rw [hbody, relocInstr_dummy_wax c hp])
  obtain ⟨st, hrun, hsz, hinv, hroots⟩ := elabFuncWith_shaped fr
    { kEnvAt fs T0 T1 Ls with globals := [] } (fs.map (·.2.1))
    (fun j h => kEnvAt_lookup fs T0 T1 Ls hlen j t h) hsh hcalls hd L.field
    ⟨Convert.localName 0, L.x0⟩ ⟨Convert.localName 1, L.x1⟩ rfl rfl
  refine ⟨ib, st, rfl, hsh, ?_, hsz, hinv, hroots⟩
  simp only [KFnElabs, kfnAt, hL]
  exact hrun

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

/-- **Every function field elaborates**, given `callsOk`, plain trees and the fuel bound. -/
theorem kfnElabs_all (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (hB : BodiesOk fs Ls)
    (hcalls : callsOk fs = true) (hp : ∀ p ∈ fs, p.2.2.Plain)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) := by
  intro y hy
  have hz := mem_zip_of_mem_zipIdx_zip fs Ls 0 y hy
  have hmem : y.1.1 ∈ fs := (List.of_mem_zip hz).1
  have hc : y.1.1.2.2.callsOk (fs.map (·.2.1)) = true := by
    simp only [callsOk, List.all_eq_true] at hcalls
    exact hcalls _ hmem
  exact kfnElabs fr fs T0 T1 Ls hlen y.1.2 y.1.1.2 y.1.1.1 y.2 hc (hp _ hmem) (hd _ hmem)
    (hB _ hz)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab
