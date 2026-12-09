module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescent.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Total.Thms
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

/-! # Production elaboration of located `LCTree` bodies

The induction along `nestDepth` uses the public dispatcher steps from `KTreesDescent`.
A plain expression may leave its root flexible. A checked argument settles the whole
region. Both runs preserve the preceding cells, including those of declared locals.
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

/-- The dispatcher can visit a literal's magnitude or negated magnitude before the
ascription. These subterms need not themselves be shaped at the function's width. -/
private inductive Core (z : String) : Instr Loc → Prop
  | pos (lo : Loc) : Core z (.mk (.int z) lo {})
  | neg (lo lop li : Loc) : Core z (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int z) li {})) lo {})

private theorem core_lit (z : Int) (lo lop li : Loc) :
    Core (toString z.natAbs) (litCoreAt z lo lop li) := by
  unfold litCoreAt
  split <;> constructor

private def CoreRun (env : ModuleEnv) (i : Instr Loc) (run : ElabM TypedInstr) : Prop :=
  ∀ {z : String}, Core z i → (Literal.intType z = .number ∨ Literal.intType z = .largeInt) →
    ∀ s, (run.run env).run s = .ok (litTypedOf i s.store.nodes.size,
      { s with store := (s.store.make (Literal.intType z)).2 })

private theorem core_step (cfg : Config) (env : ModuleEnv) (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hi : ∀ z l, nestDepth (.mk (.int z) l {}) < nestDepth i →
      CoreRun env (.mk (.int z) l {}) (ei (.mk (.int z) l {}))) :
    CoreRun env i (elabDescWith cfg ei ec i) := by
  intro z hz hv s
  cases hz with
  | pos lo => exact descStep_int cfg ei ec z lo {} env s _ rfl hv
  | neg lo lop li =>
    have h := hi z li (by simp [nestDepth, descDepth]) (.pos li) hv s
    exact descStep_neg cfg ei ec ⟨.neg, lop⟩ _ lo {} env s _ _ _ rfl h rfl
      (by simp only [get_make_size]; exact hv)

private theorem core_at_two (cfg : Config) (env : ModuleEnv) (i : Instr Loc) :
    CoreRun env i (elabAt cfg 2 i) := by
  apply core_step cfg env i (elabAt cfg 1) (elabCheckedAt cfg 1)
  intro z l _ z' hz hv s
  cases hz
  exact descStep_int cfg (elabAt cfg 0) (elabCheckedAt cfg 0) z l {} env s _ rfl hv

/-- Transport the existing literal store invariant by matching its run at three steps
(magnitude, optional negation, optional ascription). -/
private theorem lit_step_eq (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (b : BitVec t.width) (lo lop li lc : Loc) (s : State)
    (hi : ∀ j, nestDepth j < nestDepth (kLitAt t b lo lop li lc) → CoreRun env j (ei j)) :
    ((elabDescWith (configWith fr false) ei ec (kLitAt t b lo lop li lc)).run env).run s =
      ((elabAt (configWith fr false) 3 (kLitAt t b lo lop li lc)).run env).run s := by
  have hmag : b.toInt.natAbs < 2 ^ 64 := by
    have := BitVec.le_toInt (x := b)
    have := BitVec.toInt_lt (x := b)
    cases t <;> simp only [Silmaril.Wasm.IntType.width] at * <;> omega
  have hv : Literal.intType (toString b.toInt.natAbs) = .number ∨
      Literal.intType (toString b.toInt.natAbs) = .largeInt := by
    unfold Literal.intType
    rw [Literal.int64_repr hmag]
    simp only
    split <;> simp
  let cfg := configWith fr false
  cases t with
  | i32 =>
    have hz := core_lit b.toInt lo lop li
    exact (core_step cfg env _ ei ec (fun _ _ h => hi _ h) hz hv s).trans
      (core_step cfg env _ (elabAt cfg 2) (elabCheckedAt cfg 2)
        (fun _ _ _ => core_at_two cfg env _) hz hv s).symm
  | i64 =>
    erw [kLitAt_i64 b lo lop li lc] at hi ⊢
    have he : litCoreAt b.toInt lo lop li = intLitAt64 b lo lop li := by
      have h := kLitAt_i64 b lo lop li lc
      simpa only [kLitAt, i64LitAt, Instr.mk.injEq, InstrDesc.cast.injEq, and_true] using h
    have hz := he ▸ core_lit b.toInt lo lop li
    have ha := hi _ (by simp [i64LitAt, nestDepth, descDepth]) hz hv s
    have hb := core_at_two cfg env _ hz hv s
    have hc : (litTypedOf (intLitAt64 b lo lop li) s.store.nodes.size).info.cells =
        #[s.store.nodes.size] := by unfold intLitAt64; split <;> rfl
    have ht : (s.store.make (Literal.intType (toString b.toInt.natAbs))).2.get s.store.nodes.size =
        .number ∨ (s.store.make (Literal.intType (toString b.toInt.natAbs))).2.get
          s.store.nodes.size = .largeInt := by simpa only [get_make_size] using hv
    exact (descStep_i64cast fr ei ec b lo lop li lc env s _ _ _ ha hc ht).trans
      (elabAt_i64Lit_cast fr 2 b lo lop li lc env s _ _ _ hb hc ht).symm

/-- In check position the root has settled, so there are no flexible exceptions. -/
private def TreeRun (env : ModuleEnv) (ws : List Silmaril.Wasm.IntType)
    (t : Silmaril.Wasm.IntType) (m : Nat) (checked : Bool)
    (i : Instr Loc) (run : ElabM TypedInstr) : Prop :=
  ∀ {c : LCTree t m}, c.Shaped i → c.callsOk ws = true →
    ∀ s, LocalsTypedN s (kVal t) m → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', (run.run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t)
          (if checked then [] else [st'.find (c.cell s.store.nodes.size)]) ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]?

private theorem checked_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType) (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hi : TreeRun env ws t n0 false i (ei i)) :
    TreeRun env ws t n0 true i (elabCheckedDescWith (configWith fr false) ei ec (kVal t) i) := by
  intro c hsh hc s hs hd hnl
  obtain ⟨st, hrun, hsz, hinv, hag⟩ := hi hsh hc s hs hd hnl
  have hr := cell_range c s.store.nodes.size
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  have hval := torFlex_of_invS st _ (kVal t) _ hinv hr.1 (by omega)
  have h := checkedDescStep_flex fr ei ec (kVal t) hT i env s { s with store := st } _ _
    (shaped_kcallArg hsh) hrun (typedAt_cells hsh _) hval
  obtain ⟨hi', hsz', hag'⟩ := check_settles st _ (kVal t) _ hinv hr.1 (by omega)
  exact ⟨_, h, hsz'.trans hsz, hi', fun j hj => (hag' j hj).trans (hag j hj)⟩

private theorem tree_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    (i : Instr Loc) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hi : ∀ j, nestDepth j < nestDepth i → TreeRun env ws t n0 false j (ei j))
    (hcore : ∀ j, nestDepth j < nestDepth i → CoreRun env j (ei j))
    (hcheck : ∀ j, nestDepth j < nestDepth i → TreeRun env ws t n0 true j (ec (kVal t) j)) :
    TreeRun env ws t n0 false i (elabDescWith (configWith fr false) ei ec i) := by
  intro c hsh hc s hs hd hnl
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  cases hsh with
  | «local» k x info hints hx =>
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype (kVal t))).2, ?_, ?_, ?_, make_agree _ _⟩
    · rw [descStep_get (configWith fr false) ei ec x info hints env s l (kVal t) hl hlt hu]
      rfl
    · simp [Store.make, LCTree.cellCount]
    · exact StoreInvS.mono ((storeInvS_nil _ _ _).2 (inv_make _ _ hd)) (by simp)
  | lit b lo lop li lc =>
    rw [lit_step_eq fr env ei ec b lo lop li lc s hcore]
    exact elabAt_kLit fr 2 t b lo lop li lc (by cases t <;> simp only [litDepth] <;> split <;> omega)
      env s hd
  | bin o a b op ia ib info hints hop ha hb =>
    simp only [LCTree.callsOk, Bool.and_eq_true] at hc
    have iha := hi ia (by simp only [nestDepth, descDepth, listDepth]; omega) ha
    have ihb := hi ib (by simp only [nestDepth, descDepth, listDepth]; omega) hb
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 s hs hd hnl
    have hs1 := LocalsTypedN.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 { s with store := st1 } hs1 hi1.1
      hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨hi, _, hTa, hTb, hlt, hrootb, _⟩ := pair_facts st1 st2 _ _ (kVal t) _ _ hi1 hi2 hag2
      hs1z ⟨hra.1, by omega⟩ ⟨hrb.1, by omega⟩
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    obtain ⟨st'', hrun, hP⟩ := descStep_binOp (configWith fr false) ei ec op ia ib info hints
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
  | rot o a b mth finfo fhints ia ib info hints hrot hm ha hb =>
    simp only [LCTree.callsOk, Bool.and_eq_true] at hc
    have iha := hi ia (by simp only [nestDepth, descDepth, listDepth]; omega) ha
    have ihb := hi ib (by simp only [nestDepth, descDepth, listDepth]; omega) hb
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1 s hs hd hnl
    have hs1 := LocalsTypedN.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 { s with store := st1 } hs1 hi1.1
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
    obtain ⟨v, hrun, hv, _⟩ := descStep_rot_flex fr ei ec ia ib mth finfo fhints info hints env s
      { s with store := st1 } { s with store := st2 } _ _ _ _ (kVal t) hm' hT hA
      (typedAt_cells ha _) hTa1 hB (typedAt_cells hb _) hTa hTb
    have hmi := merge_invS st2 _ (kVal t) _ hi _ _ v hra.1 (by omega) (by omega) (by omega) hlt
      (by simp) hv
    refine ⟨_, by rw [hrun]; rfl, ?_, ?_, fun j hj => (hmi.2.2.1 j hj).trans (hagree j hj)⟩
    · rw [hmi.2.1]; simp only [LCTree.cellCount]; omega
    · simp only [LCTree.cell]; rw [hmi.2.2.2.2.1]; exact hmi.1
  | call j a b f cinfo chints ia ib info hints hf htg ha hb =>
    simp only [LCTree.callsOk, Bool.and_eq_true, beq_iff_eq] at hc
    have iha := hcheck ia (by simp only [nestDepth, descDepth, listDepth]; omega) ha
    have ihb := hcheck ib (by simp only [nestDepth, descDepth, listDepth]; omega) hb
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha hc.1.2 s hs hd hnl
    have hs1 := LocalsTypedN.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hc.2 { s with store := st1 } hs1 hi1.1 hnl
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hcall := descStep_call fr ei ec f cinfo chints ia ib info hints env s
      { s with store := st1 } { s with store := st2 } t _ _ (by rw [hf]; exact hnl j)
      (by rw [hf]; exact hsig j hc.1.1) htg hA hB
      (KCallArg.not_labelled (shaped_kcallArg ha))
      (KCallArg.not_labelled (shaped_kcallArg hb))
    have hi12 := widenS st1 st2 _ _ (kVal t) [] [] (by omega) hi1 hi2 hag2
    have hmk := make_invS st2 _ (kVal t) _ hi12 (.valtype (kVal t)) (Or.inl rfl)
    refine ⟨(st2.make (.valtype (kVal t))).2, ?_, ?_, ?_, ?_⟩
    · rw [hcall]; simp only [LCTree.typedAt, hs2z, annot]
    · simp only [make_size, LCTree.cellCount, hs2z]; omega
    · refine StoreInvS.restrict hmk (fun r hr _ w hw => ?_)
      simp only [List.append_nil, List.mem_singleton] at hr; subst hr
      simp [Store.make] at hw; exact hw.symm
    · intro i hi
      rw [make_agree st2 _ i (by omega)]
      exact (hag2 i (by omega)).trans (hag1 i hi)

/-- Both properties carry their own shape premises. The check step uses plain
elaboration at the same depth, and calls check their arguments at strictly smaller depth. -/
private theorem tree_runs (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    (n : Nat) (i : Instr Loc) :
    TreeRun env ws t n0 false i (elabAt (configWith fr false) n i) ∧
      TreeRun env ws t n0 true i (elabCheckedAt (configWith fr false) n (kVal t) i) := by
  have h := elabAt_induction (cfg := configWith fr false) (S := fun _ => True) (μ := nestDepth)
    (R := fun j run => CoreRun env j run ∧ TreeRun env ws t n0 false j run)
    (RC := fun j ty run => ty = kVal t → TreeRun env ws t n0 true j run)
    (by intro j _; omega)
    (by
      intro j _ ei ec hi hc
      exact ⟨core_step _ env j ei ec (fun _ _ h => (hi _ trivial h).1),
        tree_step fr env ws hsig j ei ec (fun k h => (hi k trivial h).2)
          (fun k h => (hi k trivial h).1) (fun k h => hc k trivial h _ rfl)⟩)
    (by
      intro j _ ei ec hi _ ty hty
      subst ty
      exact checked_step fr env ws j ei ec (hi j trivial (le_refl _)).2)
    n i trivial
  exact ⟨h.1.2, h.2 _ rfl⟩

/-- **The dispatcher on a shaped tree.** The only flexible root left is the tree's own. -/
theorem elabAt_shaped (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : LCTree t n0} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    ∀ n s, LocalsTypedN s (kVal t) n0 → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) n i).run env).run s =
          .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + c.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t) [st'.find (c.cell s.store.nodes.size)] ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  fun n => (tree_runs fr env ws hsig n i).1 hsh hc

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
    (hc : e.callsOk ws = true) (n : Nat) (s : State)
    (hs : LocalsTypedN s (kVal t) n0) (hds : StoreDesc s.store) (hnl : NoFn s)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype (kVal t)) :
    ∃ st', ((elabAt (configWith fr false) (n + 1) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.cellCount ∧
      StoreInv st' s.store.nodes.size (kVal t) ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  obtain ⟨x, v, info, hints, rfl, hx, hv, -, -⟩ := hsh
  obtain ⟨st', hrun, hsz, hi, hag⟩ :=
    (tree_runs fr env ws hsig n v).2 hv hc s hs hds hnl
  have hra := cell_range e s.store.nodes.size
  have hinv := (storeInvS_nil _ _ _).1 hi
  refine ⟨st', ?_, hsz, hinv, hag⟩
  have hres : ∀ σ : State, σ.locals = s.locals →
      resolveVariable x env σ = .ok (.local_ l, σ) := by
    intro σ hσ
    simp only [resolveVariable, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hσ, hx, hl, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  simp only [ReaderT.run, StateT.run] at hrun ⊢
  rw [elabAt_succ]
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
  obtain ⟨x, -, hrun⟩ := elabAt_declShaped cfg env t hsh (dispatchFuel - 1)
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
    (σ : State) (hI : DInv t n0 base σ) (hN : NoFn σ) :
    ∃ σ', Step (elabWith (configWith fr false)) env j σ
        (e.typedSetAt j σ.store.nodes.size) σ' ∧
      DInv t n0 base σ' ∧ NoFn σ' ∧ σ'.store.nodes.size = σ.store.nodes.size + e.cellCount ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨l, hl, hlt⟩ := hI.2.2.2 k k.isLt
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_setLocal fr env ws hsig hsh hc (dispatchFuel - 1)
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
      (∀ w ∈ ws, w.2.callsOk ws0 = true) → DInv t n0 base σ → NoFn σ →
      ∃ σ', Run (elabWith (configWith fr false)) env js σ
          (lcTypedSets ws js σ.store.nodes.size) σ' ∧ DInv t n0 base σ' ∧ NoFn σ' ∧
        σ'.store.nodes.size = σ.store.nodes.size + lcCells ws ∧ Ext σ.store σ'.store ∧
        σ'.labels = σ.labels
  | [], [], σ, .nil, _, hI, hN => ⟨σ, ⟨rfl, rfl⟩, hI, hN, by simp [lcCells], ext_refl _, rfl⟩
  | w :: ws, j :: js, σ, .cons hwj hrest, hw, hI, hN => by
    obtain ⟨σ1, hst, hI1, hN1, hsz1, he1, hl1⟩ :=
      step_set fr env ws0 hsig w.1 hwj (hw w (by simp)) σ hI hN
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
    (hc : e.callsOk ws = true) (σ : State)
    (hI : DInv t n0 base σ) (hN : NoFn σ) :
    ∃ σ', Step (elabWith (configWith fr false)) env i σ (e.typedAt i σ.store.nodes.size) σ' ∧
      σ'.store.nodes.size = σ.store.nodes.size + e.cellCount ∧
      StoreInvS σ'.store base (kVal t) [σ'.store.find (e.cell σ.store.nodes.size)] ∧
      Ext σ.store σ'.store ∧ σ'.labels = σ.labels := by
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabAt_shaped fr env ws hsig hsh hc dispatchFuel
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
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true)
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
  obtain ⟨σ3, hst3, hsz3, hi3, he3, hl3⟩ := step_value fr env ws0 hsig hsh hc σ2 hI2 hN2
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
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true)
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
    seqWith_lc fr env ws0 hsig nl ws e ds js i hds hjs hw hsh hc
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
theorem elabFuncWith_lc_total (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (loc : Loc)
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
    hw hsh hc loc 2 3 S0 hI hN (hget 2 (by decide))
  simp only [ReaderT.run, StateT.run] at hbody
  rw [h3] at hbody hsz
  rw [hbody]
  exact ⟨_, rfl, hsz, hinv⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab
