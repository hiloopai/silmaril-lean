module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescent.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBodyElab
public import Silmaril.Wasm.Wax.Full.Elab.Total.Thms

@[expose] public section

/-! # Proofs: production elaboration of located `KTree` bodies at any depth

Induction along `nestDepth` (`Elab.elabAt_induction`) over the class `S` of `KTree.Shaped`
instructions with `callsOk`, together with the **literal cores** below a literal (`LitCore`:
`n` and `-n`), which a literal's step elaborates but which are not themselves shaped. The step
obligations are the public one-step lemmas of `KTreesDescent.Thms`, for any recursion:
* `R` (`KRun`) is `elabAt_shaped`'s conclusion for every shaped reading, from every state with
  the parameters typed, a store with no descending links and no local named `f_j`; and for a
  literal core, its typed tree and one fresh cell. The store **frame** (cells below the start are
  unchanged) is what carries an operand's typing across its sibling's elaboration.
* `RC` (`KRunC`) is the same after the argument's check settles its cell (`check_settles`): the
  check position elaborates the **same** instruction (`hstepC`'s allowance), then checks.
No fuel premise: the measure bound `nestDepth ≤ 2 * nestDepth` is trivial. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab

/-- A literal core with flexible type `v`: `n`, or `-n`. -/
inductive LitCore (v : InferredType) : Instr Loc → Prop
  | int (s : String) (lo : Loc) (h : Hints) (hs : Literal.intType s = v) :
      LitCore v (.mk (.int s) lo h)
  | neg (s : String) (lop lo li : Loc) (h lh : Hints) (hs : Literal.intType s = v) :
      LitCore v (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li lh)) lo h)

variable {t : Silmaril.Wasm.IntType}

/-- The states a `KTree` body is elaborated from. -/
def Pre (t : Silmaril.Wasm.IntType) (s : State) : Prop :=
  LocalsTyped s (kVal t) ∧ StoreDesc s.store ∧ ∀ j, s.locals.lookup (Convert.funcName j) = none

/-- `elabAt_shaped`'s conclusion, for a run `r` from `s`, with the given exceptional roots. -/
def KPost (c : KTree t) (i : Instr Loc) (s : State) (settled : Bool)
    (r : Except Diag (TypedInstr × State)) : Prop :=
  ∃ st', r = .ok (c.typedAt i s.store.nodes.size, { s with store := st' }) ∧
    st'.nodes.size = s.store.nodes.size + c.cellCount ∧
    StoreInvS st' s.store.nodes.size (kVal t)
      (if settled then [] else [st'.find (c.cell s.store.nodes.size)]) ∧
    ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]?

/-- The class: shaped trees with in-range calls, and literal cores. -/
def S (t : Silmaril.Wasm.IntType) (ws : List Silmaril.Wasm.IntType) (i : Instr Loc) : Prop :=
  (∃ c : KTree t, c.Shaped i ∧ c.callsOk ws = true) ∨
    ∃ v, (v = .number ∨ v = .largeInt) ∧ LitCore v i

/-- What a member's elaboration does. -/
def KRun (t : Silmaril.Wasm.IntType) (ws : List Silmaril.Wasm.IntType) (env : ModuleEnv)
    (i : Instr Loc) (m : ElabM TypedInstr) : Prop :=
  (∀ c : KTree t, c.Shaped i → c.callsOk ws = true → ∀ s, Pre t s →
    KPost c i s false ((m.run env).run s)) ∧
  (∀ v, (v = .number ∨ v = .largeInt) → LitCore v i → ∀ s,
    (m.run env).run s = .ok (litTypedOf i s.store.nodes.size,
      { s with store := (s.store.make v).2 }))

/-- What a member's check-position elaboration at `kVal t` does. -/
def KRunC (t : Silmaril.Wasm.IntType) (ws : List Silmaril.Wasm.IntType) (env : ModuleEnv)
    (i : Instr Loc) (T : IValType) (m : ElabM TypedInstr) : Prop :=
  ∀ c : KTree t, c.Shaped i → c.callsOk ws = true → T = kVal t → ∀ s, Pre t s →
    KPost c i s true ((m.run env).run s)

theorem hT (t : Silmaril.Wasm.IntType) : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by
  cases t <;> simp [Convert.numType]

/-- A literal core's step. -/
theorem core_step (cfg : Config) (env : ModuleEnv) (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hrec : ∀ v j, (v = .number ∨ v = .largeInt) → LitCore v j → nestDepth j < nestDepth i →
      ∀ s, ((ei j).run env).run s = .ok (litTypedOf j s.store.nodes.size,
        { s with store := (s.store.make v).2 }))
    (v : InferredType) (hv : v = .number ∨ v = .largeInt) (hc : LitCore v i) (s : State) :
    ((elabDescWith cfg ei ec i).run env).run s = .ok (litTypedOf i s.store.nodes.size,
      { s with store := (s.store.make v).2 }) := by
  cases hc with
  | int str lo h hs =>
    rw [descStep_int cfg ei ec str lo h env s v hs hv]; rfl
  | neg str lop lo li h lh hs =>
    have hi := hrec v (.mk (.int str) li lh) hv (.int str li lh hs)
      (by simp only [nestDepth, descDepth]; omega) s
    rw [descStep_neg cfg ei ec ⟨.neg, lop⟩ _ lo h env s _ _ _ rfl hi rfl
      (by simp only [get_make_size]; exact hv)]
    rfl

/-- An `i64` literal's step: its core is elaborated by the recursion. -/
theorem lit64_step (fr : List (String × String × Bool)) (env : ModuleEnv) (b : BitVec 64)
    (lo lop li lc : Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hrec : ∀ v j, (v = .number ∨ v = .largeInt) → LitCore v j →
      nestDepth j < nestDepth (kLitAt .i64 b lo lop li lc) →
      ∀ s, ((ei j).run env).run s = .ok (litTypedOf j s.store.nodes.size,
        { s with store := (s.store.make v).2 }))
    (s : State) (hds : StoreDesc s.store) :
    ∃ st', ((elabDescWith (configWith fr false) ei ec (kLitAt .i64 b lo lop li lc)).run
        env).run s =
        .ok (litTypedOf (kLitAt .i64 b lo lop li lc) s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + litCells .i64 ∧
      StoreInvS st' s.store.nodes.size (kVal .i64)
        [st'.find (s.store.nodes.size + litCells .i64 - 1)] ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  rw [kLitAt_i64] at hrec ⊢
  have h1 := BitVec.le_toInt (x := b)
  have h2 := BitVec.toInt_lt (x := b)
  have hmag : b.toInt.natAbs < 2 ^ 64 := by omega
  obtain ⟨v, hv, hv'⟩ : ∃ v, Literal.intType (toString b.toInt.natAbs) = v ∧
      (v = .number ∨ v = .largeInt) := ⟨_, rfl, i64_intType _ hmag⟩
  let T : IValType := kVal .i64
  refine ⟨((s.store.make (.valtype T)).2.make (.valtype T)).2, ?_, ?_, ?_, fun i hi => ?_⟩
  · have hlc : LitCore v (intLitAt64 b lo lop li) := by
      simp only [intLitAt64]
      split
      · have e : (-b.toInt).toNat = b.toInt.natAbs := by omega
        rw [e]; exact .neg _ _ _ _ _ _ hv
      · have e : b.toInt.toNat = b.toInt.natAbs := by omega
        rw [e]; exact .int _ _ _ hv
    have hcore := hrec v _ hv' hlc
      (by simp only [i64LitAt, nestDepth, descDepth]; omega) s
    have hcell : (litTypedOf (intLitAt64 b lo lop li) s.store.nodes.size).info.cells =
        #[s.store.nodes.size] := by
      simp only [intLitAt64]; split <;> rfl
    rw [descStep_i64cast fr ei ec b lo lop li lc env s _ _ _ hcore hcell
      (by simp only [get_make_size]; exact hv')]
    simp only [set_make_new, make_size]
    by_cases hneg : b.toInt < 0 <;>
      simp only [i64LitAt, intLitAt64, hneg, ↓reduceIte, litTypedOf] <;> rfl
  · simp [make_size, litCells]
  · have h0 := invS_empty s.store T hds
    have h1 := make_invS _ _ T [] h0 (.valtype T) (Or.inl rfl)
    have h2 := make_invS _ _ T _ h1 (.valtype T) (Or.inl rfl)
    have hdrop : StoreInvS ((s.store.make (.valtype T)).2.make (.valtype T)).2
        s.store.nodes.size T [] := by
      refine ⟨h2.1, h2.2.1, fun c w hc hw => ?_⟩
      rcases h2.2.2 c w hc hw with h | ⟨hm, hf⟩
      · exact Or.inl h
      · exfalso
        have hT' : w = .valtype T := by
          have hlt := ParamOpTreeElabInt.lt_of_getElem?_some hw
          simp only [Store.make, Array.size_push] at hlt hw
          have : c = s.store.nodes.size ∨ c = s.store.nodes.size + 1 := by omega
          rcases this with rfl | rfl <;>
            simp [Array.getElem?_push, Array.getElem_push] at hw <;> exact hw.symm
        subst hT'
        rcases hf with h | h <;> cases h
    exact StoreInvS.mono hdrop (by simp)
  · simp [Store.make, Array.getElem?_push, hi, Nat.ne_of_lt hi,
      Nat.ne_of_lt (Nat.lt_succ_of_lt hi)]

/-- A literal's step: an `i32` literal is its own core; an `i64` literal ascribes its core. -/
theorem lit_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (b : BitVec t.width) (lo lop li lc : Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hrec : ∀ v j, (v = .number ∨ v = .largeInt) → LitCore v j →
      nestDepth j < nestDepth (kLitAt t b lo lop li lc) →
      ∀ s, ((ei j).run env).run s = .ok (litTypedOf j s.store.nodes.size,
        { s with store := (s.store.make v).2 }))
    (s : State) (hds : StoreDesc s.store) :
    ∃ st', ((elabDescWith (configWith fr false) ei ec (kLitAt t b lo lop li lc)).run env).run s =
        .ok (litTypedOf (kLitAt t b lo lop li lc) s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + litCells t ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (s.store.nodes.size + litCells t - 1)] ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  cases t with
  | i32 =>
    have hv : Literal.intType (toString b.toInt.natAbs) = .number :=
      Literal.intType_toString_of_le_i32 (i32_mag_le b)
    refine ⟨(s.store.make .number).2, ?_, make_size _ _, ?_, fun i hi => ?_⟩
    · have hlc : LitCore .number (kLitAt .i32 b lo lop li lc) := by
        simp only [kLitAt, litCoreAt]
        split
        · exact .neg _ _ _ _ _ _ hv
        · exact .int _ _ _ hv
      exact core_step (configWith fr false) env _ ei ec hrec .number (Or.inl rfl) hlc s
    · have h := make_invS s.store s.store.nodes.size (kVal .i32) [] (invS_empty _ _ hds) .number
        (Or.inr (Or.inl rfl))
      simp only [litCells, Nat.add_sub_cancel, make_find_new]
      exact h
    · simp only [Store.make]; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  | i64 => exact lit64_step fr env b lo lop li lc ei ec hrec s hds

/-- **The checked step** (`hstepC`): the recursion on the **same** instruction, then the check
settles the root of its cell. -/
theorem checked_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType) (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hself : KRun t ws env i (ei i)) (T : IValType) :
    KRunC t ws env i T (elabCheckedDescWith (configWith fr false) ei ec T i) := by
  intro c hsh hc hTe s hs
  subst hTe
  obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := hself.1 c hsh hc s hs
  have hra := cell_range c s.store.nodes.size
  have hTa := torFlex_of_invS st1 _ (kVal t) _ hi1 hra.1 (by omega)
  have hA' := checkedDescStep_flex fr ei ec (kVal t) (hT t) i env s { s with store := st1 } _ _
    (shaped_kcallArg hsh) hA (typedAt_cells hsh _) hTa
  obtain ⟨hi1', hs1z', hag1'⟩ := check_settles st1 _ (kVal t) _ hi1 hra.1 (by omega)
  refine ⟨_, hA', by rw [hs1z', hs1z], hi1',
    fun j hj => (hag1' j hj).trans (hag1 j hj)⟩

/-- **The plain step** (`hstep`), from the recursion on members of smaller `nestDepth`. -/
theorem shaped_step (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hrec : ∀ j, S t ws j → nestDepth j < nestDepth i → KRun t ws env j (ei j))
    (hrecC : ∀ j, S t ws j → nestDepth j < nestDepth i → ∀ T, KRunC t ws env j T (ec T j)) :
    KRun t ws env i (elabDescWith (configWith fr false) ei ec i) := by
  have hcore : ∀ v j, (v = .number ∨ v = .largeInt) → LitCore v j → nestDepth j < nestDepth i →
      ∀ s, ((ei j).run env).run s = .ok (litTypedOf j s.store.nodes.size,
        { s with store := (s.store.make v).2 }) :=
    fun v j hv hj hlt => (hrec j (Or.inr ⟨v, hv, hj⟩) hlt).2 v hv hj
  refine ⟨fun c hsh hc => ?_, fun v hv hl s => core_step _ env i ei ec hcore v hv hl s⟩
  cases hsh with
  | param k x info hints hx =>
    intro s hs
    obtain ⟨hs, hd, _⟩ := hs
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    rw [← hx] at hl
    refine ⟨(s.store.make (.valtype (kVal t))).2, ?_, ?_, ?_, make_agree _ _⟩
    · rw [descStep_get (configWith fr false) ei ec x info hints env s l (kVal t) hl hlt hu]
      rfl
    · simp [Store.make, KTree.cellCount]
    · exact StoreInvS.mono ((storeInvS_nil _ _ _).2 (inv_make _ _ hd)) (by simp)
  | lit b lo lop li lc =>
    intro s hs
    exact lit_step fr env t b lo lop li lc ei ec hcore s hs.2.1
  | bin o a b op ia ib info hints hop ha hb =>
    intro s hs
    obtain ⟨hs, hd, hnl⟩ := hs
    simp only [KTree.callsOk, Bool.and_eq_true] at hc
    have hla : nestDepth ia < nestDepth (Instr.mk (.binOp op ia ib) info hints) := by
      simp only [nestDepth, descDepth]; omega
    have hlb : nestDepth ib < nestDepth (Instr.mk (.binOp op ia ib) info hints) := by
      simp only [nestDepth, descDepth]; omega
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ :=
      (hrec ia (Or.inl ⟨a, ha, hc.1⟩) hla).1 a ha hc.1 s ⟨hs, hd, hnl⟩
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := (hrec ib (Or.inl ⟨b, hb, hc.2⟩) hlb).1 b hb hc.2
      { s with store := st1 } ⟨hs1, hi1.1, hnl⟩
    simp only [↓reduceIte, Bool.false_eq_true] at hi1 hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨hi, _, hTa, hTb, hlt, hrootb, _⟩ := pair_facts st1 st2 _ _ (kVal t) _ _ hi1 hi2 hag2
      hs1z ⟨hra.1, by omega⟩ ⟨hrb.1, by omega⟩
    have hagree : ∀ j, j < s.store.nodes.size → st2.nodes[j]? = s.store.nodes[j]? :=
      fun j hj => (hag2 j (by omega)).trans (hag1 j hj)
    obtain ⟨st'', hrun, hP⟩ := descStep_binOp (configWith fr false) ei ec op ia ib info hints
      env s _ _ _ _ _ _ (kVal t) o hop (hT t) hA (typedAt_cells ha _) hB (typedAt_cells hb _)
      hTa hTb
    refine ⟨st'', by rw [hrun]; rfl, ?_, ?_, ?_⟩
    · rcases hP with ⟨rfl, _, _⟩ | ⟨v, rfl, _, _⟩
      · simp only [KTree.cellCount]; omega
      · rw [(merge_nodes_size st2 _ _ v)]; simp only [KTree.cellCount]; omega
    · simp only [KTree.cell, Bool.false_eq_true, ↓reduceIte]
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
    intro s hs
    obtain ⟨hs, hd, hnl⟩ := hs
    simp only [KTree.callsOk, Bool.and_eq_true] at hc
    have hla : nestDepth ia <
        nestDepth (Instr.mk (.call (.mk (.structGet ia mth) finfo fhints) [ib]) info hints) := by
      simp only [nestDepth, descDepth, listDepth]; omega
    have hlb : nestDepth ib <
        nestDepth (Instr.mk (.call (.mk (.structGet ia mth) finfo fhints) [ib]) info hints) := by
      simp only [nestDepth, descDepth, listDepth]; omega
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ :=
      (hrec ia (Or.inl ⟨a, ha, hc.1⟩) hla).1 a ha hc.1 s ⟨hs, hd, hnl⟩
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := (hrec ib (Or.inl ⟨b, hb, hc.2⟩) hlb).1 b hb hc.2
      { s with store := st1 } ⟨hs1, hi1.1, hnl⟩
    simp only [↓reduceIte, Bool.false_eq_true] at hi1 hB hs2z hi2 hag2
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
      { s with store := st1 } { s with store := st2 } _ _ _ _ (kVal t) hm' (hT t) hA
      (typedAt_cells ha _) hTa1 hB (typedAt_cells hb _) hTa hTb
    have hmi := merge_invS st2 _ (kVal t) _ hi _ _ v hra.1 (by omega) (by omega) (by omega) hlt
      (by simp) hv
    refine ⟨_, by rw [hrun]; rfl, ?_, ?_, fun j hj => (hmi.2.2.1 j hj).trans (hagree j hj)⟩
    · rw [hmi.2.1]; simp only [KTree.cellCount]; omega
    · simp only [KTree.cell, Bool.false_eq_true, ↓reduceIte]; rw [hmi.2.2.2.2.1]; exact hmi.1
  | call j a b f cinfo chints ia ib info hints hf htg ha hb =>
    intro s hs
    obtain ⟨hs, hd, hnl⟩ := hs
    simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq] at hc
    have hla : nestDepth ia <
        nestDepth (Instr.mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints) := by
      simp only [nestDepth, descDepth, listDepth]; omega
    have hlb : nestDepth ib <
        nestDepth (Instr.mk (.call (.mk (.get f) cinfo chints) [ia, ib]) info hints) := by
      simp only [nestDepth, descDepth, listDepth]; omega
    have hra := cell_range a s.store.nodes.size
    -- the first argument, elaborated and checked by the check-position recursion
    obtain ⟨st1', hA', hs1z', hi1', hag1'⟩ :=
      hrecC ia (Or.inl ⟨a, ha, hc.1.2⟩) hla (kVal t) a ha hc.1.2 rfl s ⟨hs, hd, hnl⟩
    simp only [↓reduceIte] at hi1'
    have hs1 := LocalsTyped.transfer hs hd st1' (by omega) hag1'
    -- the second argument, from the state after the first one's check
    have hrb := cell_range b (s.store.nodes.size + a.cellCount)
    obtain ⟨st2', hB', hs2z', hi2', hag2'⟩ :=
      hrecC ib (Or.inl ⟨b, hb, hc.2⟩) hlb (kVal t) b hb hc.2 rfl { s with store := st1' }
        ⟨hs1, hi1'.1, hnl⟩
    simp only [↓reduceIte] at hB' hs2z' hi2' hag2'
    rw [hs1z'] at hB' hs2z' hi2' hag2'
    -- the call
    have hcall := descStep_call fr ei ec f cinfo chints ia ib info hints env s
      { s with store := st1' } { s with store := st2' } t (a.typedAt ia s.store.nodes.size)
      (b.typedAt ib (s.store.nodes.size + a.cellCount)) (by rw [hf]; exact hnl j)
      (by rw [hf]; exact hsig j hc.1.1) htg hA' hB'
      (Param.KTreesCallElab.KCallArg.not_labelled (shaped_kcallArg ha))
      (Param.KTreesCallElab.KCallArg.not_labelled (shaped_kcallArg hb))
    have hagree2 : ∀ i, i < s.store.nodes.size + a.cellCount → st2'.nodes[i]? = st1'.nodes[i]? :=
      fun i hi => hag2' i hi
    have hi12 := widenS st1' st2' _ _ (kVal t) [] [] (by omega) hi1' hi2' hagree2
    have hmk := make_invS st2' _ (kVal t) _ hi12 (.valtype (kVal t)) (Or.inl rfl)
    refine ⟨(st2'.make (.valtype (kVal t))).2, ?_, ?_, ?_, ?_⟩
    · rw [hcall]; simp only [KTree.typedAt, hs2z', annot]
    · simp only [make_size, KTree.cellCount, hs2z']; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine StoreInvS.restrict hmk (fun r hr _ w hw => ?_)
      simp only [List.append_nil, List.mem_singleton] at hr; subst hr
      simp [Store.make] at hw; exact hw.symm
    · intro i hi
      rw [make_agree st2' _ i (by omega)]
      exact (hagree2 i (by omega)).trans (hag1' i hi)

/-- **A shaped tree of any depth elaborates**, at every fuel of the dispatcher. -/
theorem elabAt_shaped_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) (n : Nat)
    (s : State) (hs : Pre t s) :
    KPost c i s false (((elabAt (configWith fr false) n i).run env).run s) :=
  (elabAt_induction (S := S t ws) (μ := nestDepth) (R := KRun t ws env) (RC := KRunC t ws env)
    (cfg := configWith fr false) (fun _ _ => by omega)
    (fun j _ ei ec hrec hrecC => shaped_step fr env ws hsig j ei ec hrec hrecC)
    (fun j hj ei ec hrec _ T => checked_step fr env ws j ei ec (hrec j hj (Nat.le_refl _)) T)
    n i (Or.inl ⟨c, hsh, hc⟩)).1.1 c hsh hc s hs

/-- **Production `elabWith` on a shaped tree of any depth.** -/
theorem elabWith_shaped_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true)
    (s : State) (hs : Pre t s) :
    KPost c i s false (((elabWith (configWith fr false) i).run env).run s) :=
  elabAt_shaped_total fr env ws hsig hsh hc dispatchFuel s hs

/-- `BodyRuns` with no depth bound. -/
theorem bodyRuns_total (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) :
    BodyRuns fr env c i :=
  fun s hs hds hnl => elabWith_shaped_total fr env ws hsig hsh hc s ⟨hs, hds, hnl⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry in
/-- **The function entry**, at any depth. -/
theorem elabFuncWith_shaped_total (fr : List (String × String × Bool)) (fenv : ModuleEnv)
    (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    {c : KTree t} {i : Instr Loc} (hsh : c.Shaped i) (hc : c.callsOk ws = true) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([c.typedAt i 3], st) ∧
      st.nodes.size = 3 + c.cellCount ∧ StoreInv st 3 (kVal t) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal t))) :=
  elabFuncWith_shaped_of fr fenv hsh (bodyRuns_total fr fenv ws hsig hsh hc) loc x0 x1 hx0 hx1

/-- **Every function field elaborates**, given `callsOk` and plain trees, at any depth. -/
theorem kfnElabs_all_total (fr : List (String × String × Bool)) (fs : List (String × KFn))
    (T0 T1 : KTyLocs) (Ls : List KFnLocs) (hlen : Ls.length = fs.length) (hB : BodiesOk fs Ls)
    (hcalls : callsOk fs = true) :
    ∀ y ∈ fs.zipIdx.zip Ls, ∃ ib st, y.2.body = [ib] ∧ y.1.1.2.2.Shaped ib ∧
      KFnElabs (configWith fr false) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2
        [y.1.1.2.2.typedAt ib 3] st ∧
      st.nodes.size = 3 + y.1.1.2.2.cellCount ∧ StoreInv st 3 (kVal y.1.1.2.1) ∧
      ∀ j, j < 3 → st.nodes[j]? = some (.root (.valtype (kVal y.1.1.2.1))) :=
  kfnElabs_all_of fr fs T0 T1 Ls hB fun p hp _ hsh => bodyRuns_total fr _ (fs.map (·.2.1))
    (fun j h => kEnvAt_lookup fs T0 T1 Ls hlen j p.2.1 h) hsh (callsOk_of_mem hcalls hp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesElabTotal
