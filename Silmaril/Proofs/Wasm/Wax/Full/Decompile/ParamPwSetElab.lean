module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: one parameter write, elaborated and lowered

See `Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms` for the statements. The dispatcher's
`set` arm is unfolded once (`elabAt` at `n + 3` is `elabDescWith` by `rfl`), and the value goes
through `elabCheckedAt_shaped`. The lowering's `set` arm is unfolded the same way. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The check modes of the production configuration decline a shaped tree. -/
theorem checked_none_shaped (fr : List (String × String × Bool)) (cd : Bool) (T : IValType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    ∀ ck ∈ (configWith fr cd).checked, ∀ hooks env σ,
      ck hooks T i env σ = .ok (none, σ) := by
  intro ck hck hooks env σ
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hck with rfl | rfl | rfl <;> cases hsh <;> rfl

theorem forIn_const {γ β : Type} (L : List γ) (f : γ → β → ElabM (ForInStep β)) (b : β)
    (env : ModuleEnv) (hf : ∀ x ∈ L, ∀ σ, f x b env σ = .ok (.yield b, σ)) :
    ∀ σ, forIn L b f env σ = .ok (b, σ) := by
  induction L with
  | nil => intro σ; rfl
  | cons x L ih =>
    intro σ
    simp only [List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hf x (by simp) σ]
    exact ih (fun y h => hf y (by simp [h])) σ

/-- `checkWith` of a cell holding the expected numeric type succeeds and keeps the state. -/
theorem checkWith_num (h : Hooks) (loc : Loc) (v : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hv : s.store.get v = .valtype ⟨vt, al⟩) :
    ((checkWith h loc v ⟨vt, none⟩).run env).run s = .ok ((), s) := by
  rcases hnum with rfl | rfl <;>
  simp [checkWith, check, getT, hv, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

/-- **Check position on a shaped tree.** With the production configuration, checking a shaped
tree against its own integer type elaborates it exactly as synthesis does. -/
theorem elabCheckedAt_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (n : Nat)
    (hd : e.depth ≤ n) (s : State) (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩)
    (hds : StoreDesc s.store) :
    ∃ st', ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩ i).run
        env).run s = .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? := by
  have hT : (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i32 ∨
      (⟨Convert.numType (.int t), none⟩ : IValType).typ = .i64 :=
    ParamOpTreeElabEntry.numType_int t
  obtain ⟨st', hrun, hsz, hinv, hag⟩ :=
    elabAt_shaped (configWith fr cd) env _ hT hsh n hd s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  simp only [elabCheckedAt, elabCheckedDescWith, ReaderT.run, StateT.run, bind, ReaderT.bind,
    StateT.bind, Except.bind]
  rw [forIn_const (configWith fr cd).checked _ (none, ()) env ?hf s]
  case hf =>
    intro ck hck σ0
    simp only [ReaderT.bind, bind, StateT.bind, Except.bind]
    rw [checked_none_shaped fr cd _ hsh ck hck _ env σ0]
    rfl
  simp only [ReaderT.run, StateT.run] at hrun
  simp only [ReaderT.bind, StateT.bind, bind, Except.bind]
  rw [hrun]
  have hc := ParamOpTreeElabEntry.OpTree.typedAt_cells hsh s.store.nodes.size
  have hv := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (OpTree.cell_range e _).1 (by have := (OpTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [one, hc, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure]
  have hcw := fun h => checkWith_num h i.info (e.cell s.store.nodes.size) env
    { s with store := st' } _ none (ParamOpTreeElabEntry.numType_int t) hv
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]

/-- **One parameter write.** With the production configuration, the dispatcher elaborates
`x_k = v`, for `v` shaped as `e`, to `e.typedSetAt j c`: the value is checked against the
parameter's type, which elaborates it as synthesis does, and only the store grows. -/
theorem elabAt_setShaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {k : Fin 2} {e : OpTree} {j : Instr Loc}
    (hsh : e.SetShaped k j) (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  obtain ⟨x, v, info, hints, rfl, hx, hv⟩ := hsh
  obtain ⟨l, hl, hlt, hlu⟩ := hs k
  obtain ⟨st', hrun, hsz, hinv, hag⟩ := elabCheckedAt_shaped fr cd env t hv n hd s hs hds
  refine ⟨st', ?_, hsz, hinv, hag⟩
  have hres : ∀ σ : State, σ.locals = s.locals →
      resolveVariable x env σ = .ok (.local_ l, σ) := by
    intro σ hσ
    simp only [resolveVariable, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hσ, hx, hl, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  simp only [ReaderT.run, StateT.run] at hrun ⊢
  rw [show elabAt (configWith fr cd) (n + 3) (.mk (.set x none v) info hints) =
      elabDescWith (configWith fr cd) (elabAt (configWith fr cd) (n + 2))
        (elabCheckedAt (configWith fr cd) (n + 2)) (.mk (.set x none v) info hints) from rfl]
  unfold elabDescWith
  dsimp only [Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [hres s rfl]
  simp only [getT, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, hlt, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind, StateT.bind,
    Except.bind, Option.isNone_none, ite_true, hooksOf]
  rw [hrun]
  have hc := ParamOpTreeElabEntry.OpTree.typedAt_cells hv s.store.nodes.size
  have hvc := (find_bounds st' s.store.nodes.size _ hinv (e.cell s.store.nodes.size)
    (OpTree.cell_range e _).1 (by have := (OpTree.cell_range e s.store.nodes.size).2; omega)).2.2
  simp only [one, hc]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, Array.size_singleton,
    bne_self_eq_false, Bool.false_eq_true, ite_false, Array.getElem_singleton]
  rw [hres { s with store := st' } rfl]
  simp only [ReaderT.bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, monadLift, MonadLift.monadLift, bind, pure, Except.pure,
    List.erase_of_not_mem hlu]
  have hcw := fun h loc => checkWith_num h loc (e.cell s.store.nodes.size) env
    { s with store := st' } _ none (ParamOpTreeElabEntry.numType_int t) hvc
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]
  rfl

/-- **Lowering one typed write.** Production `lowerAt` on `e.typedSetAt j c`, for the write
`x_k = v` with empty hints on the `set` node, emits the value's post-order code, then
`local.set $x_k`, and keeps the lowering state. -/
theorem lowerAt_typedSetAt_code (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) {k : Fin 2} (e : OpTree) (x : Ident) (v : Instr Loc) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k.val) (hhs : Lower.Hints.isEmpty hints = true)
    (c : Nat) (hd : e.depth < n) (hs : e.Shaped v) (hty : e.TypedInt T t v c)
    (hh : e.NoHints v) :
    ((Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run
        st = .ok (e.tcode t ++ [.localSet (.id (Convert.localName k.val))], st) := by
  have hrv := lowerAt_typedAt_code lanes T st t hloc n e v c hd hs hty hh
  simp only [ReaderT.run, StateT.run] at hrv ⊢
  rw [show Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c) =
      (do
        let code ← Lower.lowerDescWith lanes (Lower.lowerAt lanes n)
          (e.typedSetAt (.mk (.set x none v) info hints) c)
        Lower.liftE (Lower.attachHintsLast (← read).info.remap hints code)) from rfl]
  unfold Lower.lowerDescWith
  simp only [OpTree.typedSetAt, Instr.desc, bind, ReaderT.bind, StateT.bind, Except.bind, read,
    readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hrv, hx,
    hloc k]
  simp [Lower.liftE, Lower.attachHintsLast, hhs, ReaderT.bind, StateT.bind, Except.bind, bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, monadLift, MonadLift.monadLift, liftM]

/-- **A relocated write.** A statement equal up to locations to the decompiler's write
`x_k = e` (`(GStmt.setTree k e).toB.wax t`) is `x_k = v` for a `v` shaped as `e`, with empty
hints on the `set` node and on every node of `v`. -/
theorem setShaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Fin 2) (e : OpTree)
    (he : e.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((GStmt.setTree k.val e).toB.wax t)) :
    ∃ x v info hints, j = .mk (.set x none v) info hints ∧
      x.desc = Convert.localName k.val ∧ e.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧
      e.NoHints v := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc (d := .set (Convert.ident
    (Convert.localName k.val)) none e.wax) h
  obtain ⟨d, info, hints⟩ := j
  simp only [GStmt.toB, BStmt.wax, Convert.mk, Instr.noLoc, relocInstr] at h
  injection h with hd _ _
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i x op v
  injection hd with hx hop hv
  cases op with
  | some _ => simp at hop
  | none =>
    refine ⟨x, v, info, hints, rfl, ?_, OpTree.shaped_of_reloc l e he v hv, hh,
      noHints_of_reloc l e v he hv⟩
    simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using hx

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab
