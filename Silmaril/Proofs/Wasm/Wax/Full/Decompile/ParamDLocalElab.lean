module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundModuleReloc

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: declarations, writes and reads of arbitrary bound locals

See `Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms` for the statements. Each dispatcher
and lowering arm is unfolded once (`elabAt` / `lowerAt` at `n + 1` is the step function by `rfl`).
`elabAt_setLocal` follows #9291's `elabAt_setShaped`, with the target's binding and type given
directly and `uninit.erase` kept in the result. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **One declaration** `let x_k: T;`: a fresh cell holding `T`, bound to `x_k`; nothing else
changes (an integer local is not marked uninitialized). -/
theorem elabAt_declShaped (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {k : Nat}
    {j : Instr Loc} (hsh : DeclShaped t k j) (n : Nat) (s : State) :
    ∃ x : Ident, x.desc = Convert.localName k ∧
      ((elabAt cfg (n + 1) j).run env).run s =
        .ok (typedDeclAt j,
          { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                   locals := (Convert.localName k,
                     ⟨(s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).1,
                       x.loc⟩) :: s.locals }) := by
  obtain ⟨x, info, hints, rfl, hx, -⟩ := hsh
  refine ⟨x, hx, ?_⟩
  have hres := ParamOpTreeElabEntry.resolveValType_int x.loc t env s
  simp only [ReaderT.run, StateT.run] at hres ⊢
  rw [show elabAt cfg (n + 1) (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info
      hints) = elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n)
        (.mk (.let_ [(some x, some (Convert.numType (.int t)))] none) info hints) from rfl]
  unfold elabDescWith
  cases t <;>
  simp [Instr.desc, Instr.info, Instr.hints, typedDeclAt, hx, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, List.forIn_cons, List.forIn_nil,
    fresh, bindLocal, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, liftM,
    monadLift, MonadLift.monadLift, hres, Convert.numType] at hres ⊢

/-- **A write to any bound local** `x_k` holding `T`, of a value shaped as `e` (reading only the
parameters): the value is checked against `T`, the store grows, and `x_k`'s cell leaves
`uninit`. -/
theorem elabAt_setLocal (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {k : Nat} {e : OpTree} {j : Instr Loc}
    (hsh : e.SetLocal k j) (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  obtain ⟨x, v, info, hints, rfl, hx, hv, -, -⟩ := hsh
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
    StateT.modifyGet, monadLift, MonadLift.monadLift, bind, pure, Except.pure]
  have hcw := fun h loc => ParamPwSetElab.checkWith_num h loc (e.cell s.store.nodes.size) env
    { s with store := st', uninit := s.uninit.erase l.cell } _ none
    (ParamOpTreeElabEntry.numType_int t) hvc
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw]
  rfl

/-- **A read of any bound local** `x_k` holding `T`, initialized: a fresh cell holding `T`. -/
theorem elabAt_getLocal (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {k : Nat}
    {j : Instr Loc} (hsh : GetLocal k j) (n : Nat) (s : State) (l : LocalInfo)
    (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype ⟨Convert.numType (.int t), none⟩)
    (hlu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) j).run env).run s =
      .ok (typedGetAt j s.store.nodes.size,
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2 }) := by
  obtain ⟨x, info, hints, rfl, hx, -⟩ := hsh
  simp only [ReaderT.run, StateT.run]
  rw [show elabAt cfg (n + 1) (.mk (.get x) info hints) =
      elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) (.mk (.get x) info hints) from rfl]
  unfold elabDescWith
  simp [Instr.desc, Instr.info, Instr.hints, typedGetAt, resolveVariable, hx, hl, getT, hlt,
    hlu, fresh, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Store.make]

/-- **Lowering a typed write** to a local bound to `w`: the value's code, then `local.set $w`. -/
theorem lowerAt_typedSetLocal (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) {k : Nat} (e : OpTree) (x : Ident) (v : Instr Loc) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true)
    (c : Nat) (hd : e.depth < n) (hs : e.Shaped v) (hty : e.TypedInt T t v c)
    (hh : e.NoHints v) :
    ((Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run
        st = .ok (e.tcode t ++ [.localSet (.id w)], st) := by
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
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hrv, hx, hw]
  simp [Lower.liftE, Lower.attachHintsLast, hhs, ReaderT.bind, StateT.bind, Except.bind, bind,
    pure, ReaderT.pure, StateT.pure, Except.pure, monadLift, MonadLift.monadLift, liftM]

/-- **Lowering a typed read** of a local bound to `w`: `local.get $w`. -/
theorem lowerAt_typedGetLocal (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (n : Nat) {k : Nat} (x : Ident) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true) (c : Nat) :
    ((Lower.lowerAt lanes (n + 1) (typedGetAt (.mk (.get x) info hints) c)).run T).run st =
      .ok ([.localGet (.id w)], st) := by
  simp only [ReaderT.run, StateT.run]
  rw [show Lower.lowerAt lanes (n + 1) (typedGetAt (.mk (.get x) info hints) c) =
      (do
        let code ← Lower.lowerDescWith lanes (Lower.lowerAt lanes n)
          (typedGetAt (.mk (.get x) info hints) c)
        Lower.liftE (Lower.attachHintsLast (← read).info.remap hints code)) from rfl]
  unfold Lower.lowerDescWith
  simp [typedGetAt, Instr.desc, bind, ReaderT.bind, StateT.bind, Except.bind, read,
    readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hx, hw,
    Lower.liftE, Lower.attachHintsLast, hhs]

/-- A statement relocation-equal to the decompiler's write `(DStmt.set k a).wax t` is
`SetLocal`. -/
theorem setLocal_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (e : OpTree)
    (he : e.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.set k e).wax t)) : e.SetLocal k j := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc (d := .set (Convert.ident
    (Convert.localName k)) none e.wax) h
  obtain ⟨d, info, hints⟩ := j
  simp only [DStmt.wax, Convert.mk, Instr.noLoc, relocInstr] at h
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

/-- A statement relocation-equal to the decompiler's read `(DStmt.read k).wax t` is
`GetLocal`. -/
theorem getLocal_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.read k).wax t)) : GetLocal k j := by
  have hh := Param.BoundModuleRelocP.hints_of_reloc
    (d := .get (Convert.ident (Convert.localName k))) h
  obtain ⟨d, info, hints⟩ := j
  simp only [DStmt.wax, Convert.mk, Instr.noLoc, relocInstr] at h
  injection h with hd _ _
  cases d <;> simp only [relocDesc, reduceCtorEq] at hd
  rename_i x
  injection hd with hx
  exact ⟨x, info, hints, rfl, by simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc]
    using hx, hh⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab
