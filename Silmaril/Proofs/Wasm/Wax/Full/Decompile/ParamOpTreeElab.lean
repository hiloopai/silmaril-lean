module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Defs

@[expose] public section

/-! # Proofs: production elaboration of the additive operator-tree fragment

**Store lemmas.** A fresh root holds its value, and a cell whose type is a value type keeps it
when a root is pushed. Pushing only adds an index, and `find` on a cell that reaches a root is
unchanged with more fuel (`find_go_push`).

**Steps.**
* `elabAt_get_local`: a parameter read makes one fresh cell holding the local's type.
* `elabAt_binOp_num`: for `+ - *` with both operand cells typed `i32`, or both `i64`,
  `typeBinOp` goes through `checkNum`, which leaves the store unchanged. The result is the
  left cell.

**Induction.** `elabAt_additive` is induction on the tree with fuel at least its depth. The
store invariant: the store only gains `e.leaves` fresh `valtype t` roots, and the parameters'
typing is carried across (`LocalsTyped.pushN`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem pushN_size (st : Store) (v : InferredType) (k : Nat) :
    (pushN st v k).nodes.size = st.nodes.size + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pushN, Store.make, ih]; omega

theorem pushN_add (st : Store) (v : InferredType) (j k : Nat) :
    pushN (pushN st v j) v k = pushN st v (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pushN, ih]; rfl

theorem lt_of_getElem?_some {α} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with hl | hl
  · exact hl
  · simp [Array.getElem?_eq_none hl] at h

theorem find_go_push (s : Store) (v : InferredType) (n k : Nat) (c : Cell)
    (h : ∃ w, s.nodes[Store.find.go s n c]? = some (.root w)) :
    Store.find.go { s with nodes := s.nodes.push (.root v) } (n + k) c = Store.find.go s n c := by
  induction n generalizing c with
  | zero =>
    simp only [Store.find.go] at h ⊢
    obtain ⟨w, hw⟩ := h
    have hlt := lt_of_getElem?_some hw
    cases k with
    | zero => simp [Store.find.go]
    | succ k =>
      rw [Nat.zero_add]
      simp only [Store.find.go]
      rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt, hw]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [Store.find.go] at h ⊢
    cases hc : s.nodes[c]? with
    | none => simp [hc] at h
    | some nd =>
      have hlt := lt_of_getElem?_some hc
      have hp : ({ s with nodes := s.nodes.push (.root v) } : Store).nodes[c]? = some nd := by
        rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt, hc]
      rw [hp]
      cases nd with
      | link d => simp only [hc] at h; exact ih d h
      | root w => rfl

/-- A cell whose type is a value type keeps it when a fresh root is made. -/
theorem get_make_old (s : Store) (v : InferredType) (c : Cell) (t : IValType)
    (h : s.get c = .valtype t) : (s.make v).2.get c = .valtype t := by
  unfold Store.get at h ⊢
  have hr : ∃ w, s.nodes[s.find c]? = some (.root w) := by
    revert h; cases hn : s.nodes[s.find c]? with
    | none => simp
    | some nd => cases nd <;> simp
  have hf : (s.make v).2.find c = s.find c := by
    simp only [Store.make, Store.find, Array.size_push]
    exact find_go_push s v _ 1 c hr
  rw [hf]
  obtain ⟨w, hw⟩ := hr
  have hlt := lt_of_getElem?_some hw
  simp only [Store.make]
  rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
  exact h

/-- The fresh cell holds its value. -/
theorem get_make_new (s : Store) (v : InferredType) : (s.make v).2.get (s.make v).1 = v := by
  simp [Store.make, Store.get, Store.find, Store.find.go]
/-- Elaborating a parameter read: one fresh cell holding the local's type. -/
theorem elabAt_get_local (cfg : Config) (n : Nat) (x : Ident) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s : State) (l : LocalInfo) (t : IValType)
    (hl : s.locals.lookup x.desc = some l) (ht : s.store.get l.cell = .valtype t)
    (hu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) (.mk (.get x) info hints)).run env).run s =
      .ok (.mk (.get x) (annot #[s.store.nodes.size] info) hints,
        { s with store := (s.store.make (.valtype t)).2 }) := by
  have hc : s.uninit.contains l.cell = false := by simpa using hu
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints]
  simp only [resolveVariable, getT, fresh, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, StateT.get,
    StateT.modifyGet, Except.bind, Except.pure, bind, pure, get, getThe, MonadStateOf.get,
    modifyGet, MonadStateOf.modifyGet, ReaderT.run, StateT.run, Store.make, hl, ht, hc,
    Bool.false_eq_true, ↓reduceIte]

theorem elabAt_binOp_num (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Cell) (t : IValType)
    (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul)
    (ht : t.typ = .i32 ∨ t.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : s2.store.get ca = .valtype t) (htb : s2.store.get cb = .valtype t) :
    ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
      .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, s2) := by
  obtain ⟨typ, al⟩ := t
  simp only at ht
  simp only [ReaderT.run, StateT.run] at ha hb
  simp only [elabAt, elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb, one, hca, hcb]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, getT, get, getThe, MonadStateOf.get,
    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift]
  rcases ht with rfl | rfl <;> rcases hop with h | h | h <;>
    simp [h, typeBinOp, checkNum, getT, get, getThe, MonadStateOf.get, StateT.get, liftM,
      monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.bind, StateT.bind,
      Except.bind, bind, pure, ReaderT.pure, StateT.pure, Except.pure, hta, htb,
      InferredType.isAbstract, isI32, isI64, isF32, isF64]

theorem pushN_get_new (st : Store) (t : IValType) (k i : Nat) (h1 : st.nodes.size ≤ i)
    (h2 : i < st.nodes.size + k) : (pushN st (.valtype t) k).get i = .valtype t := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [pushN]
    rcases Nat.lt_or_ge i (st.nodes.size + k) with h | h
    · exact get_make_old _ _ _ _ (ih h)
    · have hi : i = (pushN st (.valtype t) k).nodes.size := by rw [pushN_size]; omega
      subst hi
      exact get_make_new _ _

theorem pushN_get_old (st : Store) (t t' : IValType) (k : Nat) (c : Cell)
    (h : st.get c = .valtype t') : (pushN st (.valtype t) k).get c = .valtype t' := by
  induction k with
  | zero => exact h
  | succ k ih => exact get_make_old _ _ _ _ ih

theorem OpTree.cell_range (e : OpTree) (c : Nat) : c ≤ e.cell c ∧ e.cell c < c + e.leaves := by
  induction e generalizing c with
  | param k => simp [OpTree.cell, OpTree.leaves]
  | bin o a b iha ihb =>
    have := iha c
    simp only [OpTree.cell, OpTree.leaves]; omega

theorem OpTree.typed_cells (e : OpTree) (he : e.Additive) (c : Nat) :
    (e.typed c).info.cells = #[e.cell c] := by
  cases e with
  | param k => rfl
  | bin o a b =>
    obtain ⟨ho, _, _⟩ := he
    rcases ho with rfl | rfl | rfl <;> rfl

theorem LocalsTyped.pushN {s : State} {t : IValType} (h : LocalsTyped s t) (k : Nat) :
    LocalsTyped { s with store := pushN s.store (.valtype t) k } t := by
  intro j
  obtain ⟨l, hl, ht, hu⟩ := h j
  exact ⟨l, hl, pushN_get_old _ _ _ _ _ ht, hu⟩

theorem elabAt_additive (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) (e : OpTree) (he : e.Additive) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t →
      ((elabAt cfg (n + 1) e.wax).run env).run s =
        .ok (e.typed s.store.nodes.size,
          { s with store := pushN s.store (.valtype t) e.leaves }) := by
  induction e with
  | param k =>
    intro n _ s hs
    obtain ⟨l, hl, hlt, hu⟩ := hs k
    simp only [OpTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc]
    rw [elabAt_get_local cfg n _ _ _ env s l t hl hlt hu]
    rfl
  | bin o a b iha ihb =>
    intro n hn s hs
    obtain ⟨ho, ha, hb⟩ := he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [OpTree.depth] at hn; omega⟩
    simp only [OpTree.depth] at hn
    have hda : a.depth ≤ m := by omega
    have hdb : b.depth ≤ m := by omega
    have hA := iha ha m hda s hs
    have hs1 := LocalsTyped.pushN hs a.leaves
    have hB := ihb hb m hdb _ hs1
    simp only [pushN_size, pushN_add] at hB
    have hra := OpTree.cell_range a s.store.nodes.size
    have hrb := OpTree.cell_range b (s.store.nodes.size + a.leaves)
    have hta := pushN_get_new s.store t (a.leaves + b.leaves) (a.cell s.store.nodes.size)
      hra.1 (by omega)
    have htb := pushN_get_new s.store t (a.leaves + b.leaves)
      (b.cell (s.store.nodes.size + a.leaves)) (by omega) (by omega)
    have key := fun op (hop : op = BinOp.add ∨ op = .sub ∨ op = .mul) =>
      elabAt_binOp_num cfg (m + 1) (Convert.L op) a.wax b.wax Loc.dummy {} env s _ _ _ _ _ _ t
        hop ht hA (OpTree.typed_cells a ha _) hB (OpTree.typed_cells b hb _) hta htb
    rcases ho with rfl | rfl | rfl <;>
      simp only [OpTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, Instr.ofDesc,
        OpTree.typed, OpTree.leaves] <;>
      first
      | exact key _ (Or.inl rfl)
      | exact key _ (Or.inr (Or.inl rfl))
      | exact key _ (Or.inr (Or.inr rfl))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElab
