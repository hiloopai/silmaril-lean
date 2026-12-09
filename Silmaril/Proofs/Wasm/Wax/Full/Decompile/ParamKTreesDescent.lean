module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesCallElab
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLitElab

@[expose] public section

/-! # Proofs: one dispatcher step on located `KTree` nodes, for any recursion

Each lemma states one `elabDescWith` / `elabCheckedDescWith` step of the production
`Registry.configWith` on a `KTree.Shaped` node (or a literal core below one) for **arbitrary**
recursions `ei` / `ec`, given what they return on the step's operands. These are the step
obligations of an induction along a syntax class with a measure; no fuel is involved.

Where the step recurses (every recursion is on a proper subterm, except the check position):
* a parameter read `.get x` (`descStep_get`) and an integer literal `.int s` (`descStep_int`):
  none;
* a negated literal `-n` (`descStep_neg`): `ei` on `n`;
* an `i64` ascription `(v : i64)` (`descStep_i64cast`): every lane declines (`i64CastOfferNone`),
  then `ei v`;
* `a op b` (`descStep_binOp`): `ei a`, `ei b`;
* a rotation `a.rotl(b)` (`descStep_rot_flex`): the method lane runs `ei a` (a grandchild) and
  `ei b`;
* a direct call `f_j(a, b)` (`descStep_call`): the earlier lanes decline, the calls lane classifies
  the callee as direct (no local `f_j`, the signature in the environment), does **not**
  elaborate the callee and runs `ec (kVal t)` on each argument. `trailingOperand` is not reached;
* the check position on a call argument (`checkedDescStep_flex`): the check modes decline, then
  `ei` on the **same** instruction, then `checkWith`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab

/-- **Call node, one dispatcher step, any hooks.** The step uses only `ec (kVal t)` on the two
argument subterms (direct callee: no `trailingOperand`, callee not elaborated). -/
theorem descStep_call (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (f : Ident) (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((ec (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((ec (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((elabDescWith (configWith fr false) ei ec (callAt f cinfo chints a b info hints)).run
        env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b'])
          ⟨#[s2.store.nodes.size], info⟩ hints,
        { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) := by
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  have ha' : (((hooksOf (configWith fr false) ei ec).elabChecked (kVal t) a).run env).run s =
      .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr false) ei ec).elabChecked (kVal t) b).run env).run s1 =
      .ok (b', s2) := hb
  generalize hh : hooksOf (configWith fr false) ei ec = h at ha' hb'
  have hdec := lanes_decline_call h f cinfo chints a b info hints env s
  have hlane := callsLane_run fr h f cinfo chints a b info hints env s _ (fun E =>
    elabCall_direct E h f cinfo chints a b info hints env s s1 s2 t a' b' hloc hsig htg ha' hb'
      hla hlb)
  have h1 := hdec Control.lane (by simp)
  have h2 := hdec Methods.lane (by simp)
  have h3 := hdec Memory.lane (by simp)
  have h4 := hdec Simd.lane (by simp)
  have h5 := hdec (GC.lane false) (by simp)
  have h6 := hdec (Handlers.laneWith (customDescriptors := false)) (by simp)
  simp only [ReaderT.run, StateT.run, callAt] at h1 h2 h3 h4 h5 h6 hlane
  simp only [elabDescWith, callAt, Instr.desc, hcfg, hh, List.forIn_cons,
    List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run,
    h1, h2, h3, h4, h5, h6, hlane, pure, ReaderT.pure, StateT.pure, Except.pure]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab in
/-- **binOp, one step, any hooks.** Direct `ei a`, `ei b` (children); lanes are not consulted. -/
theorem descStep_binOp (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Nat) (T : IValType) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = some op.desc) (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((ei a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((ei b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ st'', ((elabDescWith cfg ei ec (.mk (.binOp op a b) info hints)).run env).run s =
        .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, { s2 with store := st'' }) ∧
      ((st'' = s2.store ∧ s2.store.get ca = .valtype T ∧ s2.store.get cb = .valtype T) ∨
        ∃ v, st'' = s2.store.merge ca cb v ∧ TorFlex T v ∧
          (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T)) := by
  obtain ⟨st'', htb', hP⟩ := typeBinOp_flex op o hop ca cb T hT env s2 hta htb
  refine ⟨st'', ?_, hP⟩
  simp only [ReaderT.run, StateT.run] at ha hb htb'
  have hone : ∀ (x : TypedInstr) (c : Nat) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  obtain ⟨odesc, oloc⟩ := op
  simp only at hop htb'
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints, ReaderT.run, StateT.run,
    bind, ReaderT.bind, StateT.bind, Except.bind, ha, hb, hone _ _ _ hca, hone _ _ _ hcb, getT,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases o <;> simp [Convert.intBinOp] at hop <;> subst hop <;>
    simp only [ReaderT.bind, bind, StateT.bind, Except.bind, htb', annot, ReaderT.pure, pure,
      StateT.pure, Except.pure]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab in
/-- **i64 literal cast, one step, any hooks.** Every lane declines (`i64CastOfferNone`, generic in
the hooks), then `ei` on the inner literal subterm. -/
theorem descStep_i64cast (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (b : BitVec 64) (lo lop li lc : Loc) (env : ModuleEnv) (s s1 : State) (v' : TypedInstr)
    (c : Nat)
    (hv : ((ei (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hc : v'.info.cells = #[c])
    (ht : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabDescWith (configWith fr false) ei ec (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[s1.store.nodes.size], lc⟩ {},
        { s1 with store := ((s1.store.set c (.valtype i64)).make (.valtype i64)).2 }) := by
  have hoff := i64CastOfferNone fr ei ec env s b lo lop li lc
  simp only [ReaderT.run, StateT.run] at hv hoff
  have hone : one v' env s1 = .ok (c, s1) := by simp only [one, hc]; rfl
  have hsz : (s1.store.set c (.valtype i64)).nodes.size = s1.store.nodes.size := by
    simp only [Store.set]; split <;> simp
  simp only [elabDescWith, i64LitAt, Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run]
  rw [show (i64LitAt b lo lop li lc) =
    .mk (.cast (intLitAt64 b lo lop li) (.ascribed .i64)) lc {} from rfl] at hoff
  erw [hoff]
  simp only [typeConversion, check, resolveValType_i64, hv, hone, bind, ReaderT.bind,
    StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  simp only [i64] at hsz
  rcases ht with ht | ht <;>
  simp [getT, ht, setT, i64, fresh, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify,
    get, getThe, MonadStateOf.get, StateT.get, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, annot, Store.make, hsz]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab in
/-- **Rotation on operands typed `T` or flexible, one step, any hooks.** -/
theorem descStep_rot_flex (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (ia ib : Instr Loc)
    (m : Ident) (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Nat) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((ei ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : TorFlex T (s1.store.get ca))
    (hb : ((ei ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ v, ((elabDescWith (configWith fr false) ei ec
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb v }) ∧ TorFlex T v ∧
      (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T) := by
  obtain ⟨v, hI, hv⟩ := checkInt_flex m.loc ca cb T hT env s2 hta htb
  refine ⟨v, ?_, hv⟩
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  have ha' : (((hooksOf (configWith fr false) ei ec).elabInstr ia).run env).run s =
      .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr false) ei ec).elabInstr ib).run env).run s1 =
      .ok (b', s2) := hb
  generalize hh : hooksOf (configWith fr false) ei ec = h at ha' hb'
  have h1 := control_decline_method h ia ib m finfo fhints info hints env s
  simp only [ReaderT.run, StateT.run] at h1 ha' hb' hI
  have hone : ∀ (x : TypedInstr) (c : Nat) (σ : State), x.info.cells = #[c] →
      one x env σ = .ok (c, σ) := by
    intro x c σ hx; simp only [one, hx]; rfl
  have hnr : ∀ w, TorFlex T w → Methods.isRefT w = false := by
    intro w hw
    obtain ⟨typ, al⟩ := T
    simp only at hT
    rcases hw with rfl | rfl | rfl <;> rcases hT with rfl | rfl <;> rfl
  have hna : ∀ w, TorFlex T w → w.isAbstract = false := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> rfl
  have hbin : ("rotl" ∈ ["rotl", "rotr", "min", "max", "copysign"]) ∧
      ("rotr" ∈ ["rotl", "rotr", "min", "max", "copysign"]) := by decide
  have hun : ("rotl" ∉ ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor",
      "trunc", "nearest", "sqrt", "to_bits", "from_bits"]) ∧ ("rotr" ∉ ["clz", "ctz", "popcnt",
      "extend8_s", "extend16_s", "abs", "ceil", "floor", "trunc", "nearest", "sqrt", "to_bits",
      "from_bits"]) := by decide
  simp only [elabDescWith, Instr.desc, hcfg, hh, List.forIn_cons, bind, ReaderT.bind,
    StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, pure, ReaderT.pure, StateT.pure,
    Except.pure]
  simp only [Methods.lane, Methods.elabLane, Methods.elabMethod, Instr.desc]
  rcases hm with hm | hm <;>
  simp [hm, ha', hb', hone _ _ _ hca, hone _ _ _ hcb, getT, hnr _ hta1, hna _ hta, hna _ htb,
    hI, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, ReaderT.pure, StateT.pure, Except.pure, List.mapM_cons, List.mapM_nil, liftM,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, hbin, hun]


/-- **Parameter read, one step, any hooks.** No recursion. -/
theorem descStep_get (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (x : Ident) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s : State) (l : LocalInfo) (t : IValType)
    (hl : s.locals.lookup x.desc = some l) (ht : s.store.get l.cell = .valtype t)
    (hu : l.cell ∉ s.uninit) :
    ((elabDescWith cfg ei ec (.mk (.get x) info hints)).run env).run s =
      .ok (.mk (.get x) (annot #[s.store.nodes.size] info) hints,
        { s with store := (s.store.make (.valtype t)).2 }) := by
  have hc : s.uninit.contains l.cell = false := by simpa using hu
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  simp only [resolveVariable, getT, fresh, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, StateT.get,
    StateT.modifyGet, Except.bind, Except.pure, bind, pure, get, getThe, MonadStateOf.get,
    modifyGet, MonadStateOf.modifyGet, ReaderT.run, StateT.run, Store.make, hl, ht, hc,
    Bool.false_eq_true, ↓reduceIte]

/-- **Integer literal, one step, any hooks.** No recursion; one fresh flexible cell. -/
theorem descStep_int (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (s : String) (info : Loc) (hints : Hints) (env : ModuleEnv) (st : State) (v : InferredType)
    (ht : Literal.intType s = v) (hv : v = .number ∨ v = .largeInt) :
    ((elabDescWith cfg ei ec (.mk (.int s) info hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], info⟩ hints,
        { st with store := (st.store.make v).2 }) :=
  elab_int_numeric_stage cfg ei ec s info hints env st v ht hv

/-- **Negated literal, one step, any hooks.** `ei` on the operand; the cell is reused. -/
theorem descStep_neg (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (op : Located UnOp) (a : Instr Loc) (info : Loc)
    (hints : Hints) (env : ModuleEnv) (s s1 : State) (a' : TypedInstr) (c : Nat)
    (hop : op.desc = .neg)
    (ha : ((ei a).run env).run s = .ok (a', s1)) (hc : a'.info.cells = #[c])
    (hv : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabDescWith cfg ei ec (.mk (.unOp op a) info hints)).run env).run s =
      .ok (.mk (.unOp op a') ⟨#[c], info⟩ hints, s1) := by
  simp only [ReaderT.run, StateT.run] at ha
  have hone : one a' env s1 = .ok (c, s1) := by simp only [one, hc]; rfl
  rcases op with ⟨od, ol⟩
  simp only at hop; subst hop
  rcases hv with hv | hv <;>
  simp [elabDescWith, Instr.desc, Instr.info, ha, hone, typeUnOp, getT, hv, bind,
    ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, annot, ReaderT.run, StateT.run, Instr.hints]

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab in
/-- **Check position on an operand typed `T` or flexible, one step, any hooks.** The check modes
decline, `ei` runs on the **same** instruction, and a flexible cell is set to `T`. -/
theorem checkedDescStep_flex (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (T : IValType) (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv)
    (s s' : State) (x' : TypedInstr) (c : Nat) (hx0 : KCallArg x.desc)
    (hx : ((ei x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : TorFlex T (s'.store.get c)) :
    ((elabCheckedDescWith (configWith fr false) ei ec T x).run env).run s =
      .ok (x', { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) := by
  have hcfg : (configWith fr false).checked =
      [Control.checked, GC.checkedMode false, Handlers.checked] := rfl
  have hw : ∀ h, ((checkWith h x.info c T).run env).run s' =
      .ok ((), { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) := by
    intro h
    rcases ht with ht | ht
    · simp only [ht, ↓reduceIte]
      exact Param.KTreesCallElab.checkWith_settled h x.info c T hT env s' ht
    · have hne : s'.store.get c ≠ .valtype T := by
        rcases ht with ht | ht <;> rw [ht] <;> simp
      simp only [hne, ↓reduceIte]; exact checkWith_flex h x.info c T hT env s' ht
  generalize hh : hooksOf (configWith fr false) ei ec = h
  have hck : ∀ ck ∈ (configWith fr false).checked,
      ((ck h T x).run env).run s = .ok (none, s) := by
    rcases x with ⟨d, i, hs⟩
    exact Silmaril.Wasm.Wax.Full.Decompile.Param.checked_decline fr h T d i hs env s hx0
  have h1 := hck Control.checked (by simp [hcfg])
  have h2 := hck (GC.checkedMode false) (by simp [hcfg])
  have h3 := hck Handlers.checked (by simp [hcfg])
  have hw := hw h
  simp only [ReaderT.run, StateT.run] at h1 h2 h3 hx hw
  have hone : ((one x').run env).run s' = .ok (c, s') := by
    simp only [one, hc]; rfl
  simp only [ReaderT.run, StateT.run] at hone
  simp only [elabCheckedDescWith, hcfg, hh, List.forIn_cons, List.forIn_nil, bind,
    ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, h2, h3, pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [← hh] at hw ⊢
  simp only [hooksOf] at hw ⊢
  simp only [hx, hone, hw]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent
