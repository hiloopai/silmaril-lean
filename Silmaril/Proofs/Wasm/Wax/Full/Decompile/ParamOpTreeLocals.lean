module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeLocals.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeLocals

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Lower

theorem liftE_state {α : Type} (e : Except String α) (T : Typing) (st st' : LState) (r : α)
    (h : Lower.liftE e T st = .ok (r, st')) : st' = st := by
  cases e with
  | ok a => exact (Prod.mk.inj (Except.ok.inj
      (show (Except.ok (a, st) : Except String (α × LState)) = .ok (r, st') from h))).2.symm
  | error m => exact nomatch (show (Except.error m : Except String (α × LState)) = .ok (r, st') from h)

theorem operandType_run (i : TypedInstr) (T : Typing) (st : LState) :
    Lower.operandType i T st = .ok ((T.valType? i).getD .i32, st) := by
  cases h : T.valType? i <;>
    simp [Lower.operandType, h, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
      readThe, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]

/-- One dispatcher step on a typed operator tree preserves the lowering state, given a
recursion `F` that does on the subtrees. Both `lowerAt` and `lowerFuel` take this step. -/
theorem step_typedAt_state (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w)
    (F : TypedInstr → LowerM (List Target.TInstr))
    (ih : ∀ (e : OpTree) (i : Instr Loc) (c : Nat), e.Shaped i → e.NoRefLeft T i c →
      ∀ r st', ((F (e.typedAt i c)).run T).run st = .ok (r, st') → st' = st) :
    ∀ (e : OpTree) (i : Instr Loc) (c : Nat), e.Shaped i → e.NoRefLeft T i c →
    ∀ r st', (((do
      let code ← Lower.lowerDescWith lanes F (e.typedAt i c)
      liftE (attachHintsLast (← read).info.remap (e.typedAt i c).hints code)) :
        LowerM (List Target.TInstr)).run T).run st = .ok (r, st') → st' = st := by
  intro e i c hs hn r st' h
  cases hs with
  | param k x info hints hx =>
    obtain ⟨w, hw⟩ := hloc k
    have hw' : st.locals.lookup x.desc = some w := hx ▸ hw
    simp only [OpTree.typedAt, Lower.lowerDescWith, Instr.desc] at h
    simp [ReaderT.run, StateT.run, read, MonadReader.read,
      MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure,
      StateT.pure, StateT.get, Except.pure, Except.bind, bind, ReaderT.bind,
      StateT.bind, StateT.get, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, MonadLiftT.monadLift, hw'] at h
    exact liftE_state _ T st st' r h
  | bin o a b op ia ib info hints hop ha hb =>
    -- `hr` must stay in context: `simp` uses it to discard the reference-operand lane branch.
    obtain ⟨hr, hna, hnb⟩ := hn
    simp only [OpTree.typedAt, Lower.lowerDescWith, Instr.desc] at h
    simp [ReaderT.run, StateT.run, read, MonadReader.read,
      MonadReaderOf.read, ReaderT.read, readThe, pure, ReaderT.pure,
      StateT.pure, Except.pure, Except.bind, bind, ReaderT.bind, StateT.bind] at h
    cases h1 : F (a.typedAt ia c) T st with
    | error _ => rw [h1] at h; exact nomatch h
    | ok v =>
    obtain ⟨ca, st1⟩ := v
    have e1 : st1 = st := ih a ia c ha hna ca st1 h1
    subst e1
    rw [h1] at h
    cases h2 : F (b.typedAt ib (c + a.leaves)) T st1 with
    | error _ => simp [h2] at h
    | ok v =>
    obtain ⟨cb, st2⟩ := v
    have e2 : st2 = st1 := ih b ib (c + a.leaves) hb hnb cb st2 h2
    subst e2
    simp only [h2] at h
    cases h3 : operandType (a.typedAt ia c) T st2 with
    | error _ => simp [h3] at h
    | ok v =>
    obtain ⟨ty, st3⟩ := v
    have e3 : st3 = st2 := by
      rw [operandType_run] at h3; cases h3; rfl
    subst e3
    simp only [h3] at h
    cases h4 : liftE (binop op.desc ty) T st3 with
    | error _ => simp [h4] at h
    | ok v =>
    obtain ⟨ci, st4⟩ := v
    have e4 : st4 = st3 := liftE_state _ T st3 st4 ci h4
    subst e4
    simp only [h4] at h
    exact liftE_state _ T st4 st' r h

/-- The capped dispatcher `lowerFuel` preserves the lowering state on typed operator trees. -/
theorem lowerFuel_typedAt_state (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w) :
    ∀ (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat), e.Shaped i → e.NoRefLeft T i c →
    ∀ r st', ((Lower.lowerFuel lanes n (e.typedAt i c)).run T).run st = .ok (r, st') → st' = st := by
  intro n
  induction n with
  | zero =>
    intro e i c _ _ r st' h
    exact nomatch (show (Except.error "lowering: instructions nested too deeply" :
      Except String (List Target.TInstr × LState)) = .ok (r, st') from h)
  | succ n ih => exact step_typedAt_state lanes T st hloc _ ih

theorem lowerAt_typedAt_state (lanes : List Lower.LowerLane) (T : Typing) (st : LState)
    (hloc : ∀ k : Fin 2, ∃ w, st.locals.lookup (Convert.localName k.val) = some w) :
    ∀ (n : Nat) (e : OpTree) (i : Instr Loc) (c : Nat), e.Shaped i → e.NoRefLeft T i c →
    ∀ r st', ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (r, st') → st' = st := by
  intro n
  induction n with
  | zero => exact fun e i c hs hn => lowerFuel_typedAt_state lanes T st hloc _ e i c hs hn
  | succ n ih => exact step_typedAt_state lanes T st hloc _ ih

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeLocals
