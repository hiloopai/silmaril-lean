module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallElabKit

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: production elaboration of located `LCTree` bodies

* `elabAt_shaped`: `ParamKTreesBodyElab.elabAt_shaped` with the parameter leaf replaced by a read
  of any local `x_k`, `k < n` (`LocalsTypedN`, `elabAt_get_local`, `inv_make`). Literals,
  operators, rotations and calls are `KTree`'s cases verbatim.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit

variable {t : Silmaril.Wasm.IntType} {n0 : Nat}

theorem cell_range (c : LCTree t n0) (k : Nat) : k ≤ c.cell k ∧ c.cell k < k + c.cellCount := by
  induction c generalizing k with
  | «local» _ => simp [LCTree.cell, LCTree.cellCount]
  | lit _ => cases t <;> simp [LCTree.cell, LCTree.cellCount, litCells]
  | bin o a b iha ihb =>
    have := iha k
    simp only [LCTree.cell, LCTree.cellCount]; omega
  | call j a b iha ihb => simp only [LCTree.cell, LCTree.cellCount]; omega

theorem typedAt_cells {c : LCTree t n0} {i : Instr Loc} (h : c.Shaped i) (k : Nat) :
    (c.typedAt i k).info.cells = #[c.cell k] := by
  cases h
  case lit b lo lop li lc => exact litTyped_cells t b lo lop li lc k
  all_goals rfl

theorem shaped_kcallArg {c : LCTree t n0} {i : Instr Loc} (h : c.Shaped i) :
    KCallArg i.desc := by
  cases h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  · rename_i b lo lop li lc
    cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> simp [KCallArg, Instr.desc]
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))

/-- **The dispatcher on a shaped tree.** The only flexible root left is the tree's own. -/
theorem elabAt_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : LCTree t n0} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    ∀ n, c.elabDepth ≤ n → ∀ s, LocalsTypedN s (kVal t) n0 → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  induction hsh with
  | «local» k x info hints hx =>
    intro n _ s hs hd _
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype (kVal t))).2, ?_, ?_, ?_, make_agree _ _⟩
    · rw [elabAt_get_local (configWith fr false) n x info hints env s l (kVal t) hl hlt hu]
      rfl
    · simp [Store.make, LCTree.cellCount]
    · exact StoreInvS.mono ((storeInvS_nil _ _ _).2 (inv_make _ _ hd)) (by simp)
  | lit b lo lop li lc =>
    intro n hn s _ hd _
    exact elabAt_kLit fr n t b lo lop li lc hn env s hd
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [LCTree.callsOk, Bool.and_eq_true] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [LCTree.elabDepth] at hn; omega⟩
    simp only [LCTree.elabDepth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 m (by omega) s hs hd hnl
    have hs1 := LocalsTypedN.transfer hs hd st1 (by omega) hag1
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
      · simp only [LCTree.cellCount]; omega
      · rw [(merge_nodes_size st2 _ _ v)]; simp only [LCTree.cellCount]; omega
    · simp only [LCTree.cell]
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
    simp only [LCTree.callsOk, Bool.and_eq_true] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [LCTree.elabDepth] at hn; omega⟩
    simp only [LCTree.elabDepth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 m (by omega) s hs hd hnl
    have hs1 := LocalsTypedN.transfer hs hd st1 (by omega) hag1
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
    · rw [hmi.2.1]; simp only [LCTree.cellCount]; omega
    · simp only [LCTree.cell]; rw [hmi.2.2.2.2.1]; exact hmi.1
  | call j a b f cinfo chints ia ib info hints hf htg ha hb iha ihb =>
    intro n hn s hs hd hnl
    simp only [LCTree.callsOk, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by simp only [LCTree.elabDepth] at hn; omega⟩
    simp only [LCTree.elabDepth] at hn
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
    have hs1 := LocalsTypedN.transfer hs hd st1' (by omega) hag1''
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
      (KCallArg.not_labelled (shaped_kcallArg ha))
      (KCallArg.not_labelled (shaped_kcallArg hb))
    have hagree2 : ∀ i, i < s.store.nodes.size + a.cellCount → st2'.nodes[i]? = st1'.nodes[i]? :=
      fun i hi => (hag2' i hi).trans (hag2 i (by omega))
    have hi12 := widenS st1' st2' _ _ (kVal t) [] [] (by omega) hi1' hi2' hagree2
    have hmk := make_invS st2' _ (kVal t) _ hi12 (.valtype (kVal t)) (Or.inl rfl)
    refine ⟨(st2'.make (.valtype (kVal t))).2, ?_, ?_, ?_, ?_⟩
    · rw [hcall]; simp only [LCTree.typedAt, hs2z', hs2z, annot]
    · simp only [make_size, LCTree.cellCount, hs2z', hs2z]; omega
    · refine StoreInvS.restrict hmk (fun r hr _ w hw => ?_)
      simp only [List.append_nil, List.mem_singleton] at hr; subst hr
      simp [Store.make] at hw; exact hw.symm
    · intro i hi
      rw [make_agree st2' _ i (by omega)]
      exact (hagree2 i (by omega)).trans (hag1'' i hi)


/-! ## Statements -/


/-- No function name is bound as a local, so a call's callee resolves to the function. -/
def NoFn (σ : State) : Prop := ∀ j, σ.locals.lookup (Convert.funcName j) = none

theorem holeEvents_shaped {c : LCTree t n0} {i : Instr Loc} (hsh : c.Shaped i) :
    (holeEvents i).filter (·.1) = [] := by
  induction hsh with
  | «local» k x info hints hx =>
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

/-- **A write `x_k = v`** of a shaped value to a bound local of the function's width: the value
is elaborated against the local's type, which settles its root. -/
theorem elabAt_setLocal (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {k : Nat} {e : LCTree t n0} {j : Instr Loc} (hsh : e.SetLocal k j)
    (hc : e.callsOk ws = true) (n : Nat) (hd : e.elabDepth ≤ n) (s : State)
    (hs : LocalsTypedN s (kVal t) n0) (hds : StoreDesc s.store) (hnl : NoFn s)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype (kVal t)) :
    ∃ st', ((elabAt (configWith fr false) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.cellCount ∧
      StoreInv st' s.store.nodes.size (kVal t) ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  obtain ⟨x, v, info, hints, rfl, hx, hv, -, -⟩ := hsh
  obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := elabAt_shaped fr env ws hsig hv hc n hd s hs hds hnl
  have hra := cell_range e s.store.nodes.size
  have hTa := torFlex_of_invS st1 _ (kVal t) _ hi1 hra.1 (by omega)
  have hrun := elabCheckedAt_flex fr (n + 1) (kVal t) hT v env s { s with store := st1 } _ _
    (shaped_kcallArg hv) hA (typedAt_cells hv _) hTa
  obtain ⟨hi1', hs1z', hag1'⟩ := check_settles st1 _ (kVal t) _ hi1 hra.1 (by omega)
  generalize (if st1.get (e.cell s.store.nodes.size) = .valtype (kVal t) then st1
    else st1.set (e.cell s.store.nodes.size) (.valtype (kVal t))) = st' at hrun hi1' hs1z' hag1'
  simp only at hrun
  have hinv := (storeInvS_nil _ _ _).1 hi1'
  refine ⟨st', ?_, by omega, hinv, fun i hi => (hag1' i hi).trans (hag1 i hi)⟩
  have hres : ∀ σ : State, σ.locals = s.locals →
      resolveVariable x env σ = .ok (.local_ l, σ) := by
    intro σ hσ
    simp only [resolveVariable, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hσ, hx, hl, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  simp only [ReaderT.run, StateT.run] at hrun ⊢
  rw [show elabAt (configWith fr false) (n + 3) (.mk (.set x none v) info hints) =
      elabDescWith (configWith fr false) (elabAt (configWith fr false) (n + 2))
        (elabCheckedAt (configWith fr false) (n + 2)) (.mk (.set x none v) info hints) from rfl]
  unfold elabDescWith
  dsimp only [Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [hres s rfl]
  simp only [getT, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, hlt, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind, StateT.bind,
    Except.bind, Option.isNone_none, ite_true, hooksOf]
  rw [hrun]
  have hcl := typedAt_cells hv s.store.nodes.size
  have hvc := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    hra.1 (by omega)).2.2
  simp only [one, hcl]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, Array.size_singleton,
    bne_self_eq_false, Bool.false_eq_true, ite_false, Array.getElem_singleton]
  rw [hres { s with store := st' } rfl]
  simp only [ReaderT.bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, monadLift, MonadLift.monadLift, bind, pure, Except.pure]
  have hcw := fun h loc => checkWith_num h loc (e.cell s.store.nodes.size) env
    { s with store := st', uninit := s.uninit.erase l.cell } _ none
    (numType_int t) hvc
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]
  rfl

theorem localsTypedN_of_dInv {m base : Nat} {σ : State}
    (h : DInv t m base σ) : LocalsTypedN σ (kVal t) m := fun k =>
  let ⟨l, hl, hg⟩ := h.2.2.2 k.val k.isLt
  ⟨l, hl, hg, by rw [h.1]; simp⟩

/-- A declaration keeps function names unbound. -/
theorem step_decl_noFn (cfg : Config) (env : ModuleEnv) {m : Nat}
    {j : Instr Loc} (hsh : DeclShaped t m j) (base : Nat) (σ : State) (hI : DInv t m base σ)
    (hN : NoFn σ) :
    ∃ σ', Step (elabWith cfg) env j σ (typedDeclAt j) σ' ∧ DInv t (m + 1) base σ' ∧ NoFn σ' ∧
      σ'.store.nodes.size = σ.store.nodes.size + 1 ∧ Ext σ.store σ'.store ∧
      σ'.labels = σ.labels := by
  obtain ⟨σ', hst, hI', hsz, he, hl⟩ := step_decl cfg env t hsh base σ hI
  obtain ⟨x, -, hrun⟩ := elabAt_declShaped cfg env t hsh 99999
    { σ with reachable := true, holes := [], blockArgs := #[] }
  have h := hrun.symm.trans hst.2.2.2.2.2.1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨σ', hst, hI', fun i => ?_, hsz, he, hl⟩
  rw [← h.2]
  have hne : (Convert.funcName i == Convert.localName m) = false := by
    simpa using funcName_ne_localName i m
  simp only [List.lookup, hne]
  exact hN i

/-- **The declarations** `x_m, …, x_{m+len-1}`, keeping function names unbound. -/
theorem run_decls_noFn (cfg : Config) (env : ModuleEnv) (base : Nat) :
    ∀ (len m : Nat) (ds : List (Instr Loc)) (σ : State),
      List.Forall₂ (DeclShaped t) (List.range' m len) ds → DInv t m base σ → NoFn σ →
      ∃ σ', Run (elabWith cfg) env ds σ (ds.map typedDeclAt) σ' ∧
        DInv t (m + len) base σ' ∧ NoFn σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + len ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | 0, m, ds, σ, h, hI, hN => by
    cases h
    exact ⟨σ, ⟨rfl, rfl⟩, hI, hN, rfl, ext_refl _, rfl⟩
  | len + 1, m, d :: ds, σ, .cons hd hrest, hI, hN => by
    obtain ⟨σ1, hst, hI1, hN1, hsz1, he1, hl1⟩ := step_decl_noFn cfg env hd base σ hI hN
    obtain ⟨σ2, hrun, hI2, hN2, hsz2, he2, hl2⟩ :=
      run_decls_noFn cfg env base len (m + 1) ds σ1 hrest hI1 hN1
    refine ⟨σ2, ⟨_, σ1, _, rfl, hst, hrun⟩, ?_, hN2, by omega, ext_trans he1 he2,
      hl2.trans hl1⟩
    rw [show m + (len + 1) = m + 1 + len by omega]
    exact hI2

theorem lcCells_cons (w : Fin n0 × LCTree t n0) (ws : List (Fin n0 × LCTree t n0)) :
    lcCells (w :: ws) = w.2.cellCount + lcCells ws := by simp [lcCells]

/-- A write to a local is a `Step`, and keeps `DInv` and `NoFn`. -/
theorem step_set (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {base : Nat} (k : Fin n0) {e : LCTree t n0}
    {j : Instr Loc} (hsh : e.SetLocal k.val j) (hc : e.callsOk ws = true)
    (hd : e.elabDepth ≤ 99997) (σ : State) (hI : DInv t n0 base σ) (hN : NoFn σ) :
    ∃ σ', Step (elabWith (configWith fr false)) env j σ
        (e.typedSetAt j σ.store.nodes.size) σ' ∧
      DInv t n0 base σ' ∧ NoFn σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + e.cellCount ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨l, hl, hlt⟩ := hI.2.2.2 k k.isLt
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_setLocal fr env ws hsig hsh hc 99997 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } (localsTypedN_of_dInv hI)
    hI.2.1.1 hN l hl hlt
  refine ⟨_, ⟨?_, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, ?_, hN, hsz,
    ⟨by rw [hsz]; exact Nat.le_add_right _ _, hag⟩, rfl⟩
  · obtain ⟨x, v, info, hints, rfl, -, hv, -, -⟩ := hsh
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, holeEvents_shaped hv]
  all_goals try (obtain ⟨x, v, info, hints, rfl, -, -, -, -⟩ := hsh; first | (intro; rfl) | rfl)
  · exact dInv_extend hI (by simp [hI.1]) rfl hinv (by rw [hsz]; exact Nat.le_add_right _ _) hag

/-- **The writes**, as a `Run`. -/
theorem run_sets (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {base : Nat} :
    ∀ (ws : List (Fin n0 × LCTree t n0)) (js : List (Instr Loc)) (σ : State),
      List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js →
      (∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) → DInv t n0 base σ → NoFn σ →
      ∃ σ', Run (elabWith (configWith fr false)) env js σ
          (lcTypedSets ws js σ.store.nodes.size) σ' ∧ DInv t n0 base σ' ∧ NoFn σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + lcCells ws ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | [], [], σ, .nil, _, hI, hN => ⟨σ, ⟨rfl, rfl⟩, hI, hN, by simp [lcCells], ext_refl _, rfl⟩
  | w :: ws, j :: js, σ, .cons hwj hrest, hw, hI, hN => by
    obtain ⟨σ1, hst, hI1, hN1, hsz1, he1, hl1⟩ :=
      step_set fr env ws0 hsig w.1 hwj (hw w (by simp)).1 (hw w (by simp)).2 σ hI hN
    obtain ⟨σ2, hrun, hI2, hN2, hsz2, he2, hl2⟩ := run_sets fr env ws0 hsig ws js σ1 hrest
      (fun w' hw' => hw w' (by simp [hw'])) hI1 hN1
    refine ⟨σ2, ⟨_, σ1, _, rfl, hst, ?_⟩, hI2, hN2, by rw [hsz2, hsz1, lcCells_cons]; omega,
      ext_trans he1 he2, hl2.trans hl1⟩
    rw [hsz1] at hrun
    exact hrun

/-- The value is a `Step`; its root is the only flexible cell of its region. -/
theorem step_value (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {base : Nat} {e : LCTree t n0} {i : Instr Loc} (hsh : e.Shaped i)
    (hc : e.callsOk ws = true) (hd : e.elabDepth ≤ 99999) (σ : State)
    (hI : DInv t n0 base σ) (hN : NoFn σ) :
    ∃ σ', Step (elabWith (configWith fr false)) env i σ (e.typedAt i σ.store.nodes.size) σ' ∧
      σ'.store.nodes.size = σ.store.nodes.size + e.cellCount ∧
      StoreInvS σ'.store base (kVal t) [σ'.store.find (e.cell σ.store.nodes.size)] ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped fr env ws hsig hsh hc 99999 hd
    { σ with reachable := true, holes := [], blockArgs := #[] } (localsTypedN_of_dInv hI)
    hI.2.1.1 hN
  simp only at hsz hinv hag
  have hw := widenS σ.store st' base σ.store.nodes.size (kVal t) [] _ hI.2.2.1
    ((storeInvS_nil _ _ _).2 hI.2.1) hinv hag
  refine ⟨_, ⟨holeEvents_shaped hsh, ?_, ?_, ?_, ?_, hrun, rfl, rfl⟩, hsz, hw,
    ⟨by rw [hsz]; exact Nat.le_add_right _ _, hag⟩, rfl⟩
  all_goals cases hsh
  all_goals first
    | (intro; rfl)
    | rfl
    | (cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> first | (intro; rfl) | rfl)

theorem foldl_lcTypedSets (ws : List (Fin n0 × LCTree t n0)) (js : List (Instr Loc))
    (c : Nat) (st : Array Cell) :
    (lcTypedSets ws js c).foldl (fun st j' => st ++ j'.info.cells) st = st := by
  induction ws generalizing js c st with
  | nil => simp [lcTypedSets]
  | cons w ws ih =>
    cases js with
    | nil => simp [lcTypedSets]
    | cons j js =>
      simp only [lcTypedSets, List.foldl_cons]
      have : (w.2.typedSetAt j c).info.cells = #[] := by
        unfold LCTree.typedSetAt; split <;> rfl
      rw [this, Array.append_empty, ih]

/-! ## The function body -/

/-- **`seqWith` on an `LCFn` body**: declarations, writes, then the value. -/
theorem seqWith_lc (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (hd : e.elabDepth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (base : Nat)
    (s : State) (hI : DInv t 2 base s) (hN : NoFn s) :
    ∃ σ', ((seqWith (elabWith (configWith fr false)) (ds ++ js ++ [i]) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ lcTypedSets ws js (s.store.nodes.size + nl) ++
            [e.typedAt i (s.store.nodes.size + nl + lcCells ws)],
          #[e.cell (s.store.nodes.size + nl + lcCells ws)], true), σ') ∧
      σ'.store.nodes.size = s.store.nodes.size + nl + lcCells ws + e.cellCount ∧
      StoreInvS σ'.store base (kVal t)
        [σ'.store.find (e.cell (s.store.nodes.size + nl + lcCells ws))] ∧
      Ext s.store σ'.store ∧ σ'.labels = s.labels := by
  rw [dDeclIdx_eq] at hds
  obtain ⟨σ1, hr1, hI1, hN1, hsz1, he1, hl1⟩ :=
    run_decls_noFn (configWith fr false) env base nl 2 ds { s with reachable := true } hds hI hN
  rw [show 2 + nl = 2 + nl from rfl] at hI1
  obtain ⟨σ2, hr2, hI2, hN2, hsz2, he2, hl2⟩ := run_sets fr env ws0 hsig ws js σ1 hjs hw hI1 hN1
  obtain ⟨σ3, hst3, hsz3, hi3, he3, hl3⟩ := step_value fr env ws0 hsig hsh hc hd σ2 hI2 hN2
  have hrun := run_append _ _ _ _ _ _ _ hr1 (run_append _ _ _ _ _ _ _ hr2
    (show Run (elabWith (configWith fr false)) env [i] σ2 [e.typedAt i σ2.store.nodes.size] σ3
      from ⟨_, σ3, [], rfl, hst3, rfl, rfl⟩))
  have h1 : σ1.store.nodes.size = s.store.nodes.size + nl := hsz1
  rw [h1] at hrun
  rw [hsz2, h1] at hrun
  have hseq := seqWith_run _ tr env _ s _ _ hrun
  simp only [List.foldl_append, foldl_decls, foldl_lcTypedSets, List.foldl_cons, List.foldl_nil,
    typedAt_cells hsh, Array.empty_append] at hseq
  simp only [List.append_assoc]
  refine ⟨_, hseq, ?_, ?_, ?_, ?_⟩
  · simp only [hsz3, hsz2, h1]
  · rw [hsz2, h1] at hi3; exact hi3
  · exact ext_trans he1 (ext_trans he2 he3)
  · exact hl3.trans (hl2.trans hl1)

/-- The function body after setup: the end checks the value against the result cell, which
settles the value's root. -/
theorem elabFuncWithBody_lc (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (hd : e.elabDepth ≤ 99999)
    (loc : Loc) (rc : Cell) (base : Nat) (s : State) (hI : DInv t 2 base s) (hN : NoFn s)
    (hrc : s.store.get rc = .valtype (kVal t)) :
    ∃ s', ((elabFuncWithBody (configWith fr false) [Convert.numType (.int t)] (ds ++ js ++ [i])
        loc none #[rc]).run env).run s =
      .ok (ds.map typedDeclAt ++ lcTypedSets ws js (s.store.nodes.size + nl) ++
          [e.typedAt i (s.store.nodes.size + nl + lcCells ws)], s') ∧
      s'.store.nodes.size = s.store.nodes.size + nl + lcCells ws + e.cellCount ∧
      StoreInv s'.store base (kVal t) := by
  let L : LabelInfo := ⟨none, some #[rc], [], false⟩
  obtain ⟨σ', hseq, hsz, hinv, hext, hlab⟩ :=
    seqWith_lc fr env ws0 hsig nl ws e ds js i hds hjs hw hsh hc hd
      (some (kVal t, elabCheckedWith (configWith fr false))) base
      { s with labels := L :: s.labels } hI hN
  simp only at hsz hinv hext hlab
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
  simp only [hlab]
  have hret : ∀ b,
      retagLastBlock (ds.map typedDeclAt ++ lcTypedSets ws js (s.store.nodes.size + nl) ++
        [e.typedAt i (s.store.nodes.size + nl + lcCells ws)])
        #[e.cell (s.store.nodes.size + nl + lcCells ws)] b #[rc] = false := by
    intro b
    simp [retagLastBlock, divergentInferredBlock, typedAt_cells hsh]
  have hrlt : (rc : Nat) < s.store.nodes.size := lt_size_of_get s.store rc _ hrc
  have hr' : σ'.store.get rc = .valtype (kVal t) := by
    rw [← get_prefix s.store σ'.store hI.2.1.1 rc hrlt (Nat.lt_of_lt_of_le hrlt hext.1)
      (fun i hi => (hext.2 i (Nat.lt_of_le_of_lt hi hrlt)).symm)]
    exact hrc
  simp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  generalize hv : e.cell (s.store.nodes.size + nl + lcCells ws) = v at hinv ⊢
  have hcr := cell_range e (s.store.nodes.size + nl + lcCells ws)
  rw [hv] at hcr
  have hb : base ≤ v := by have := hI.2.2.1; omega
  have hvs : v < σ'.store.nodes.size := by omega
  have hTv := torFlex_of_invS σ'.store base (kVal t) v hinv hb hvs
  obtain ⟨hset, hsz', _⟩ := check_settles σ'.store base (kVal t) v hinv hb hvs
  by_cases hT' : σ'.store.get v = .valtype (kVal t)
  · have hcv := checkValues_num (hooksOf (configWith fr false)
      (elabWith (configWith fr false)) (elabCheckedWith (configWith fr false))) loc v rc env
      { σ' with locals := s.locals, labels := σ'.labels.tail } _ none none
      (numType_int t) hr' hT'
    simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
    rw [hcv]
    simp only [hT', ↓reduceIte] at hset
    exact ⟨_, rfl, hsz, (storeInvS_nil _ _ _).1 hset⟩
  · have hflex : FlexInt (σ'.store.get v) := hTv.resolve_left hT'
    have hcv := checkValues_flex (hooksOf (configWith fr false) (elabWith (configWith fr false))
      (elabCheckedWith (configWith fr false))) loc v rc (kVal t)
      (numType_int t) env
      { σ' with locals := s.locals, labels := σ'.labels.tail } hr' hflex
    simp only [ReaderT.run, StateT.run, hooksOf, Option.map] at hcv
    rw [hcv]
    simp only [hT', ↓reduceIte] at hset hsz'
    exact ⟨_, rfl, by simp only; rw [hsz', hsz], (storeInvS_nil _ _ _).1 hset⟩

/-- **The function entry** of an `LCFn` body, as `LCFnBody` runs it. -/
theorem elabFuncWith_lc (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + lcCells ws)], st) ∧
      st.nodes.size = 3 + nl + lcCells ws + e.cellCount ∧ StoreInv st 3 (kVal t) := by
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
        by simp [S0, hx0, hx1, localName_zero,
          localName_one]; rfl,
        hget 0 (by decide), by simp [S0]⟩
    · exact ⟨⟨1, x1.loc⟩,
        by simp [S0, hx0, hx1, localName_zero,
          localName_one],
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
  have hN : NoFn S0 := by
    intro j
    have h0' : (Convert.funcName j == Convert.localName 0) = false := by
      simpa using funcName_ne_localName j 0
    have h1' : (Convert.funcName j == Convert.localName 1) = false := by
      simpa using funcName_ne_localName j 1
    simp only [S0, List.lookup, hx0, hx1, h0', h1']
  have h3 : S0.store.nodes.size = 3 := rfl
  have hI : DInv t 2 3 S0 := by
    refine ⟨rfl, ⟨hD, fun c d hc h => ?_, fun c w hc h => ?_⟩, le_refl 3, fun k hk => ?_⟩
    · have := lt_of_getElem?_some h; simp only [S0, Array.size_push, Array.size_empty] at this
      omega
    · have := lt_of_getElem?_some h; simp only [S0, Array.size_push, Array.size_empty] at this
      omega
    · obtain ⟨l, hl, hg, -⟩ := hS ⟨k, hk⟩
      exact ⟨l, hl, hg⟩
  obtain ⟨s', hbody, hsz, hinv⟩ := elabFuncWithBody_lc fr fenv ws0 hsig nl ws e ds js i hds hjs
    hw hsh hc hd loc 2 3 S0 hI hN (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  rw [h3] at hbody hsz
  rw [hbody]
  exact ⟨_, rfl, hsz, hinv⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab
