module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

@[expose] public section

/-! # Proofs: production elaboration of rotation-free operator trees

**Union-find facts.** Under `StoreDesc`:
* `find` reaches a root at or below the start (`go_desc`);
* it depends only on the nodes at or below the start, not on the fuel (`go_prefix`);
* under `StoreInv`, roots stay in the region, and region cells hold `valtype t`
  (`find_bounds`).

`merge_nodes` computes `merge` on distinct in-range roots. `merge_inv` shows that a merge
linking a higher root to a lower one preserves `StoreInv` and leaves the nodes below the region
alone.

**The `checkInt` step.** `elabAt_binOp_int`: the node is typed with the left cell, and the store
is `merge ca cb (valtype t)`.

**Induction.** `elabAt_noRot`. The left operand's cells lie below the right operand's
(`cell_range`), so the left root is below the right root, and every merge links downward. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Under `StoreDesc`, `find.go` with fuel above the index reaches a root at most the index. -/
theorem go_desc (st : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → ∀ n, c < n →
      (∃ w, st.nodes[Store.find.go st n c]? = some (.root w)) ∧ Store.find.go st n c ≤ c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    cases h : st.nodes[c]? with
    | none => exact absurd h (by rw [Array.getElem?_eq_getElem hc]; simp)
    | some nd =>
      cases nd with
      | root w => exact ⟨⟨w, h⟩, Nat.le_refl c⟩
      | link d =>
        have hdc : d < c := hd c d h
        obtain ⟨h1, h2⟩ := ih d hdc (Nat.lt_trans hdc hc) m
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
        exact ⟨h1, Nat.le_trans h2 (Nat.le_of_lt hdc)⟩


theorem go_region (st : Store) (base : Nat) (t : IValType) (hi : StoreInv st base t) :
    ∀ c, base ≤ c → c < st.nodes.size → ∀ n, c < n → base ≤ Store.find.go st n c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hb hc n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Store.find.go]
    cases h : st.nodes[c]? with
    | none => exact hb
    | some nd =>
      cases nd with
      | root w => exact hb
      | link d =>
        have hdc : d < c := hi.1 c d h
        have hbd : base ≤ d := hi.2.1 c d hb h
        exact ih d hdc hbd (Nat.lt_trans hdc hc) m (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))

theorem find_bounds (st : Store) (base : Nat) (t : IValType) (hi : StoreInv st base t) (c : Nat)
    (hb : base ≤ c) (hc : c < st.nodes.size) :
    base ≤ st.find c ∧ st.find c ≤ c ∧ st.get c = .valtype t := by
  have ⟨⟨w, hw⟩, hle⟩ := go_desc st hi.1 c hc st.nodes.size hc
  have hge := go_region st base t hi c hb hc st.nodes.size hc
  refine ⟨hge, hle, ?_⟩
  unfold Store.get
  have : st.nodes[st.find c]? = some (.root w) := hw
  rw [this, hi.2.2 _ w hge this]

/-- Under `StoreDesc`, `find.go` depends only on the nodes at or below the start, not the fuel. -/
theorem go_prefix (st st' : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → (∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) →
      ∀ n n', c < n → c < n' → Store.find.go st n c = Store.find.go st' n' c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc hagree n n' hn hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', n' = m' + 1 := ⟨n' - 1, by omega⟩
    simp only [Store.find.go]
    rw [← hagree c (Nat.le_refl c)]
    cases h : st.nodes[c]? with
    | none => rfl
    | some nd =>
      cases nd with
      | root w => rfl
      | link d =>
        have hdc : d < c := hd c d h
        exact ih d hdc (Nat.lt_trans hdc hc) (fun i hi => hagree i (Nat.le_trans hi
          (Nat.le_of_lt hdc))) m m' (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn))
          (Nat.lt_of_lt_of_le hdc (Nat.le_of_lt_succ hn'))

theorem get_prefix (st st' : Store) (hd : StoreDesc st) (c : Nat) (hc : c < st.nodes.size)
    (hc' : c < st'.nodes.size) (hagree : ∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) :
    st.get c = st'.get c := by
  have hf : st.find c = st'.find c := go_prefix st st' hd c hc hagree _ _ hc hc'
  have ⟨_, hle⟩ := go_desc st hd c hc st.nodes.size hc
  have hle' : st.find c ≤ c := hle
  unfold Store.get
  rw [← hf, hagree _ hle']


/-- The nodes after `merge`, when the two roots are distinct and in range. -/
theorem merge_nodes (st : Store) (a b : Cell) (v : InferredType) (hd : StoreDesc st)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size) (hne : st.find a ≠ st.find b) :
    (st.merge a b v).nodes =
      (st.nodes.setIfInBounds (st.find b) (.link (st.find a))).setIfInBounds (st.find a)
        (.root v) := by
  have ⟨⟨w, hw⟩, hle⟩ := go_desc st hd a ha st.nodes.size ha
  have ⟨_, hleb⟩ := go_desc st hd b hb st.nodes.size hb
  have hra : st.find a < st.nodes.size := Nat.lt_of_le_of_lt hle ha
  have hrb : st.find b < st.nodes.size := Nat.lt_of_le_of_lt hleb hb
  have hroot : st.nodes[st.find a]? = some (.root w) := hw
  simp only [Store.merge, Store.set]
  generalize st.find a = ra at *
  generalize st.find b = rb at *
  have hc : (ra != rb && decide (rb < st.nodes.size)) = true := by simp [hne, hrb]
  rw [ite_eq_left hc]
  have hs1 : ({ st with nodes := st.nodes.setIfInBounds rb (.link ra) } : Store).find ra = ra := by
    simp only [Store.find, Array.size_setIfInBounds]
    obtain ⟨m, hm⟩ : ∃ m, st.nodes.size = m + 1 :=
      ⟨st.nodes.size - 1,
        (Nat.succ_pred_eq_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).symm⟩
    rw [hm]
    simp only [Store.find.go]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne), hroot]
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  rw [hs1, ite_eq_left hra]


theorem merge_inv (st : Store) (base : Nat) (t : IValType) (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b) (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b) :
    StoreInv (st.merge a b (.valtype t)) base t ∧
      (st.merge a b (.valtype t)).nodes.size = st.nodes.size ∧
      (∀ i, i < base → (st.merge a b (.valtype t)).nodes[i]? = st.nodes[i]?) := by
  have hne : st.find a ≠ st.find b := Nat.ne_of_lt hlt
  have hn := merge_nodes st a b (.valtype t) hi.1 ha hb hne
  have ⟨hga, hla, _⟩ := find_bounds st base t hi a hba ha
  have ⟨hgb, hlb, _⟩ := find_bounds st base t hi b hbb hb
  have hra : st.find a < st.nodes.size := Nat.lt_of_le_of_lt hla ha
  have hrb : st.find b < st.nodes.size := Nat.lt_of_le_of_lt hlb hb
  generalize st.find a = ra at *
  generalize st.find b = rb at *
  have hget : ∀ i, (st.merge a b (.valtype t)).nodes[i]? =
      if i = ra then some (.root (.valtype t)) else if i = rb then some (.link ra)
      else st.nodes[i]? := by
    intro i
    rw [hn, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h1 : ra = i
    · subst h1; simp [hra]
    · by_cases h2 : rb = i
      · subst h2; simp [h1, Ne.symm h1, hrb]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [hn, Array.size_setIfInBounds, Array.size_setIfInBounds], ?_⟩
  · intro c d h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h; subst h; subst h2; exact hlt
      · simp [h1, h2] at h; exact hi.1 c d h
  · intro c d hc h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h; subst h; exact hga
      · simp [h1, h2] at h; exact hi.2.1 c d hc h
  · intro c w hc h
    rw [hget] at h
    by_cases h1 : c = ra
    · simp [h1] at h; exact h.symm
    · by_cases h2 : c = rb
      · simp [h2, Ne.symm hne] at h
      · simp [h1, h2] at h; exact hi.2.2 c w hc h
  · intro i hi'
    rw [hget]
    have h1 : i ≠ ra := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi' hga)
    have h2 : i ≠ rb := Nat.ne_of_lt (Nat.lt_of_lt_of_le hi' hgb)
    simp [h1, h2]


theorem elabAt_binOp_int (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (t : IValType) (hop : IntCheckOp op.desc)
    (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype t) (htb : s2.store.get cb = .valtype t) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[ca] info) hints,
        { s2 with store := s2.store.merge ca cb (.valtype t) }) := by
  obtain ⟨typ, al⟩ := t
  simp only at ht
  simp only [ReaderT.run, StateT.run] at ha hb
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb, one, hca, hcb]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, getT, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  obtain ⟨odesc, oloc⟩ := op
  simp only at hop
  rcases ht with rfl | rfl <;> cases odesc <;> (try (rename_i x; cases x)) <;>
    simp [IntCheckOp] at hop <;>
    simp [typeBinOp, checkInt, mergeT, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, getT, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.bind, StateT.bind, Except.bind, bind,
      pure, ReaderT.pure, StateT.pure, Except.pure, hta, htb, InferredType.isAbstract, isI32,
      isI64]


theorem typed_cells_noRot (e : OpTree) (he : OpTree.NoRot e) (c : Nat) :
    (e.typed c).info.cells = #[e.cell c] := by
  cases e with
  | param k => rfl
  | bin o a b =>
    obtain ⟨h1, h2, _, _⟩ := he
    cases o <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem lt_size_of_get (st : Store) (c : Cell) (t : IValType) (h : st.get c = .valtype t) :
    c < st.nodes.size := by
  rcases Nat.lt_or_ge c st.nodes.size with hc | hc
  · exact hc
  · exfalso
    have hf : st.find c = c := by
      unfold Store.find
      cases hn : st.nodes.size with
      | zero => rfl
      | succ m => simp only [Store.find.go]; rw [Array.getElem?_eq_none (by omega)]
    unfold Store.get at h
    rw [hf, Array.getElem?_eq_none hc] at h
    cases h

theorem lt_of_getElem?_some {α} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with hl | hl
  · exact hl
  · simp [Array.getElem?_eq_none hl] at h

theorem inv_make (st : Store) (t : IValType) (hd : StoreDesc st) :
    StoreInv (st.make (.valtype t)).2 st.nodes.size t := by
  have hget : ∀ i, (st.make (.valtype t)).2.nodes[i]? =
      if i = st.nodes.size then some (.root (.valtype t)) else st.nodes[i]? := by
    intro i
    simp only [Store.make, Array.getElem?_push]
  refine ⟨?_, ?_, ?_⟩
  · intro c d h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h
    · simp [h1] at h; exact hd c d h
  · intro c d hc h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h
    · simp [h1] at h
      have := lt_of_getElem?_some h
      omega
  · intro c w hc h
    rw [hget] at h
    by_cases h1 : c = st.nodes.size
    · simp [h1] at h; exact h.symm
    · simp [h1] at h
      have := lt_of_getElem?_some h
      omega


theorem LocalsTyped.transfer {s : State} {t : IValType} (h : LocalsTyped s t)
    (hd : StoreDesc s.store)
    (st' : Store) (hsize : s.store.nodes.size ≤ st'.nodes.size)
    (hagree : ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]?) :
    LocalsTyped { s with store := st' } t := by
  intro k
  obtain ⟨l, hl, hlt, hu⟩ := h k
  have hc := lt_size_of_get _ _ _ hlt
  refine ⟨l, hl, ?_, hu⟩
  show st'.get l.cell = _
  rw [← get_prefix s.store st' hd l.cell hc (Nat.lt_of_lt_of_le hc hsize)
    (fun i hi => (hagree i (Nat.lt_of_le_of_lt hi hc)).symm)]
  exact hlt

theorem inv_widen (st1 st2 : Store) (base base' : Nat) (t : IValType) (hbb : base ≤ base')
    (h1 : StoreInv st1 base t) (h2 : StoreInv st2 base' t)
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?) : StoreInv st2 base t := by
  refine ⟨h2.1, ?_, ?_⟩
  · intro c d hc h
    rcases Nat.lt_or_ge c base' with hl | hl
    · rw [hagree c hl] at h; exact h1.2.1 c d hc h
    · exact Nat.le_trans hbb (h2.2.1 c d hl h)
  · intro c w hc h
    rcases Nat.lt_or_ge c base' with hl | hl
    · rw [hagree c hl] at h; exact h1.2.2 c w hc h
    · exact h2.2.2 c w hl h

theorem cell_range (e : OpTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.leaves := by
  induction e generalizing c with
  | param k => simp [OpTree.cell, OpTree.leaves]
  | bin o a b iha ihb =>
    have := iha c
    simp only [OpTree.cell, OpTree.leaves]; omega

theorem elabAt_noRot (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) (e : OpTree) (he : OpTree.NoRot e) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) e.wax).run env).run s =
          .ok (e.typed s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  induction e with
  | param k =>
    intro n _ s hs hd
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    refine ⟨(s.store.make (.valtype t)).2, ?_, ?_, inv_make _ _ hd, ?_⟩
    · simp only [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc]
      rw [elabAt_get_local cfg n _ _ _ env s l t hl hlt hu]
      rfl
    · simp [Store.make, OpTree.leaves]
    · intro i hi
      simp only [Store.make]
      rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]
  | bin o a b iha ihb =>
    intro n hn s hs hd
    obtain ⟨hr1, hr2, ha, hb⟩ := he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [OpTree.depth] at hn; omega⟩
    simp only [OpTree.depth] at hn
    obtain ⟨st1, hA, hs1z, hi1, hag1⟩ := iha ha m (by omega) s hs hd
    have hs1 := LocalsTyped.transfer hs hd st1 (by omega) hag1
    obtain ⟨st2, hB, hs2z, hi2, hag2⟩ := ihb hb m (by omega) { s with store := st1 } hs1 hi1.1
    simp only at hB hs2z hi2 hag2
    rw [hs1z] at hB hs2z hi2 hag2
    have hi12 := inv_widen st1 st2 _ _ t (by omega) hi1 hi2 hag2
    have hra := cell_range a s.store.nodes.size
    have hrb := cell_range b (s.store.nodes.size + a.leaves)
    have ⟨_, hfa, hta⟩ := find_bounds st2 _ t hi12 (a.cell s.store.nodes.size) hra.1 (by omega)
    have ⟨hfb, _, htb⟩ := find_bounds st2 _ t hi2 (b.cell (s.store.nodes.size + a.leaves))
      hrb.1 (by omega)
    have hagree : ∀ i, i < s.store.nodes.size → st2.nodes[i]? = s.store.nodes[i]? :=
      fun i hi => (hag2 i (by omega)).trans (hag1 i hi)
    have hA' : ((elabAt cfg (m + 1) a.wax).run env).run s = .ok (a.typed s.store.nodes.size,
        { s with store := st1 }) := hA
    have hB' : ((elabAt cfg (m + 1) b.wax).run env).run { s with store := st1 } =
        .ok (b.typed (s.store.nodes.size + a.leaves), { s with store := st2 }) := hB
    have hca := typed_cells_noRot a ha s.store.nodes.size
    have hcb := typed_cells_noRot b hb (s.store.nodes.size + a.leaves)
    -- additive operators: `checkNum`, store unchanged
    have num := fun op (hop : op = BinOp.add ∨ op = .sub ∨ op = .mul) =>
      elabAt_binOp_num cfg (m + 1) (Convert.L op) a.wax b.wax Loc.dummy {} env s _ _ _ _ _ _ t
        hop ht hA' hca hB' hcb hta htb
    -- `checkInt` operators: one merge, linking the right root to the left root
    have hlt : st2.find (a.cell s.store.nodes.size) <
        st2.find (b.cell (s.store.nodes.size + a.leaves)) :=
      Nat.lt_of_le_of_lt hfa (Nat.lt_of_lt_of_le hra.2 hfb)
    have hmi := merge_inv st2 s.store.nodes.size t hi12 (a.cell s.store.nodes.size)
      (b.cell (s.store.nodes.size + a.leaves)) hra.1
      (Nat.le_trans (Nat.le_add_right _ _) hrb.1)
      (Nat.lt_of_lt_of_le hra.2 (by omega)) (Nat.lt_of_lt_of_le hrb.2 (by omega)) hlt
    have int := fun op (hop : IntCheckOp op) =>
      elabAt_binOp_int cfg (m + 1) (Convert.L op) a.wax b.wax Loc.dummy {} env s _ _ _ _ _ _ t
        hop ht hA' hca hB' hcb hta htb
    cases o
    all_goals try (first | exact absurd rfl hr1 | exact absurd rfl hr2)
    all_goals simp only [OpTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, OpTree.typed, OpTree.leaves]
    all_goals first
      | (refine ⟨st2, num _ ?_, ?_, hi12, hagree⟩ <;> first | (simp; done) | omega)
      | (refine ⟨_, int _ ?_, ?_, hmi.1, fun i hi => (hmi.2.2 i hi).trans (hagree i hi)⟩ <;>
          first | (simp [IntCheckOp]; done) | (rw [hmi.2.1]; omega))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabInt
