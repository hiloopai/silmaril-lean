module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs

@[expose] public section

/-! # Proofs: production direct-call elaboration

* `lanes_decline_call`: every lane registered before the calls lane (control, numeric methods,
  memory, SIMD, gc, handlers) declines a call whose callee is a plain name, without changing the
  state. Each is a closed evaluation (`rfl`).
* `callsLane_run`: the calls lane runs `Calls.elabCall` on it (`ownsCallee` holds for a `get`
  callee).
* `elabArgs_two` and `elabCall_direct`: the direct arm of `Calls.elabCall`. The callee is
  classified `direct` (a function, not a local), the hint check passes (no `targets`), the
  signature is looked up, both arguments are checked at the parameter type, and one result cell is
  made.
* `elabAt_call`: the dispatcher's `offer`, unfolded over the seven registered lanes.
* `checked_decline`, `checkWith_settled` and `elabCheckedAt_settled`: check position on a
  `KCallArg` whose single cell already holds a numeric `T`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A direct call `f(a, b)` with a plain-name callee. -/
abbrev callAt (f : Ident) (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc)
    (hints : Hints) : Instr Loc :=
  .mk (.call (.mk (.get f) cinfo chints) [a, b]) info hints

theorem lanes_decline_call (h : Hooks) (f : Ident)
    (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s : State) :
    ∀ l ∈ [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane false,
      Handlers.laneWith (customDescriptors := false)],
      ((l.run h (callAt f cinfo chints a b info hints)).run env).run s = .ok (none, s) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl


theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s = .ok (kVal t, s) := by
  cases t <;>
  simp [resolveValType, resolveValType.go, Convert.numType, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run]

theorem elabArgs_two (h : Hooks) (loc : Loc) (a b : Instr Loc) (env : ModuleEnv)
    (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (ha : ((h.elabChecked (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((h.elabChecked (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((Calls.elabArgs h loc (kSig t).params [a, b]).run env).run s = .ok ([a', b'], s2) := by
  have hr := fun l s => resolveValType_int l t env s
  simp only [ReaderT.run, StateT.run] at hr ha hb
  simp only [Calls.elabArgs, kSig, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons,
    List.mapM_nil, List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte]
  rcases a with ⟨da, ia, hia⟩
  rcases b with ⟨db, ib, hib⟩
  simp only [Instr.desc] at hla hlb ha hb
  simp only [Instr.info, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, hr,
    ha, hb, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem elabCall_direct (E : Calls.Env) (h : Hooks) (f : Ident) (cinfo : Loc) (chints : Hints)
    (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State)
    (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((h.elabChecked (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((h.elabChecked (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((Calls.elabCall E h (callAt f cinfo chints a b info hints) (.mk (.get f) cinfo chints)
        [a, b]).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b']) ⟨#[s2.store.nodes.size], info⟩
          hints, { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) := by
  have hr := fun l s => resolveValType_int l t env s
  have hargs := elabArgs_two h info a b env s s1 s2 t a' b' ha hb hla hlb
  simp only [ReaderT.run, StateT.run] at hr hargs
  have hcls : Calls.classify ⟨fun x => (s.locals.lookup x).isSome,
      fun x => (env.functions.lookup x).isSome, fun x => (E.tables.lookup x).map (·.elem)⟩
      (.mk (.get f) cinfo chints : Instr Loc) = .direct f := by
    simp [Calls.classify, hloc, hsig, Instr.desc]
  simp only [Calls.elabCall, Calls.scope, Calls.resultCells, hcls,
    Calls.checkTargets, htg, hsig, Instr.hints, Instr.desc, Instr.info, Option.bind, fresh,
    modifyGet, MonadStateOf.modifyGet, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, read, readThe, MonadReaderOf.read, MonadReader.read, liftM,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, hargs]
  simp only [kSig, List.mapM_cons, List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hr,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, Store.make]

theorem callsLane_run (fr : List (String × String × Bool)) (h : Hooks) (f : Ident) (cinfo : Loc)
    (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State)
    (r : TypedInstr × State)
    (hE : ∀ E : Calls.Env, ((Calls.elabCall E h (callAt f cinfo chints a b info hints)
      (.mk (.get f) cinfo chints) [a, b]).run env).run s = .ok r) :
    (((Calls.laneWith fr).run h (callAt f cinfo chints a b info hints)).run env).run s =
      .ok (some r.1, r.2) := by
  simp only [ReaderT.run, StateT.run] at hE
  simp only [Calls.laneWith, Calls.elab?, Calls.ownsCallee, callAt, Instr.desc, ↓reduceIte,
    bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, pure, StateT.pure, Except.pure, ReaderT.run,
    StateT.run, Functor.map, StateT.map]
  rw [hE]

theorem elabAt_call (fr : List (String × String × Bool)) (n : Nat) (f : Ident) (cinfo : Loc)
    (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((elabCheckedAt (configWith fr false) n (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((elabCheckedAt (configWith fr false) n (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((elabAt (configWith fr false) (n + 1) (callAt f cinfo chints a b info hints)).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b']) ⟨#[s2.store.nodes.size], info⟩
          hints, { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) := by
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  have ha' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabChecked (kVal t) a).run env).run s =
      .ok (a', s1) := ha
  have hb' : (((hooksOf (configWith fr false) (elabAt (configWith fr false) n)
      (elabCheckedAt (configWith fr false) n)).elabChecked (kVal t) b).run env).run s1 =
      .ok (b', s2) := hb
  generalize hh : hooksOf (configWith fr false) (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) = h at ha' hb'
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
  simp only [elabAt, elabDescWith, callAt, Instr.desc, hcfg, hh, List.forIn_cons,
    List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run,
    h1, h2, h3, h4, h5, h6, hlane, pure, ReaderT.pure, StateT.pure, Except.pure]

/-- The check modes of the production configuration decline a parameter read, an infix operator
and a call: none of them is a block, `loop`, `if`, `try` form or allocation. -/
theorem checked_decline (fr : List (String × String × Bool)) (h : Hooks) (e : IValType)
    (d : InstrDesc Loc) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State)
    (hd : KCallArg d) :
    ∀ ck ∈ (configWith fr false).checked,
      ((ck h e (.mk d info hints)).run env).run s = .ok (none, s) := by
  intro ck hck
  simp only [configWith, List.mem_cons, List.not_mem_nil, or_false] at hck
  rcases hd with ⟨x, rfl⟩ | ⟨op, a, b, rfl⟩ | ⟨f, args, rfl⟩ | ⟨x, rfl⟩ | ⟨op, a, rfl⟩ |
      ⟨v, typ, rfl⟩ <;>
  rcases hck with rfl | rfl | rfl <;> rfl

theorem checkWith_settled (h : Hooks) (loc : Loc) (c : Cell) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (s : State)
    (hc : s.store.get c = .valtype T) :
    ((checkWith h loc c T).run env).run s = .ok ((), s) := by
  rcases T with ⟨tt, ta⟩
  simp only at hT
  rcases hT with rfl | rfl <;>
  simp [checkWith, check, getT, hc, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, ValType.same]

/-- Check position on an instruction every check mode declines: production `elabCheckedAt`
elaborates it with `elabAt` at one less fuel, and the check against `T` of its single cell, which
already holds `T`, changes nothing. -/
theorem elabCheckedAt_settled (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv) (s s' : State)
    (x' : TypedInstr) (c : Cell)
    (hck : ∀ h, ∀ ck ∈ (configWith fr false).checked, ((ck h T x).run env).run s = .ok (none, s))
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : s'.store.get c = .valtype T) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s = .ok (x', s') := by
  have hcfg : (configWith fr false).checked =
      [Control.checked, GC.checkedMode false, Handlers.checked] := rfl
  generalize hh : hooksOf (configWith fr false) (elabAt (configWith fr false) n)
    (elabCheckedAt (configWith fr false) n) = h
  have h1 := hck h Control.checked (by simp [hcfg])
  have h2 := hck h (GC.checkedMode false) (by simp [hcfg])
  have h3 := hck h Handlers.checked (by simp [hcfg])
  have hw := checkWith_settled h x.info c T hT env s' ht
  simp only [ReaderT.run, StateT.run] at h1 h2 h3 hx hw
  have hone : ((one x').run env).run s' = .ok (c, s') := by
    simp only [one, hc]; rfl
  simp only [ReaderT.run, StateT.run] at hone
  simp only [elabCheckedAt, elabCheckedDescWith, hcfg, hh, List.forIn_cons, List.forIn_nil, bind,
    ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, h1, h2, h3, pure,
    ReaderT.pure, StateT.pure, Except.pure]
  rw [← hh] at hw ⊢
  simp only [hooksOf] at hw ⊢
  simp only [hx, hone, hw]

theorem KCallArg.not_labelled {d : InstrDesc Loc} (h : KCallArg d) :
    ∀ x y, d ≠ .labelled x y := by
  intro x y
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp

/-- The call with both arguments checked: each argument synthesizes one cell already holding
`kVal t` (at fuel `n`), so check position (fuel `n + 1`) returns it unchanged, and the call
(fuel `n + 2`) returns the typed direct call with one fresh result cell. -/
theorem elabAt_call_settled (fr : List (String × String × Bool)) (n : Nat) (f : Ident)
    (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (ca cb : Cell)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none) (hpa : KCallArg a.desc) (hpb : KCallArg b.desc)
    (ha : ((elabAt (configWith fr false) n a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta : s1.store.get ca = .valtype (kVal t))
    (hb : ((elabAt (configWith fr false) n b).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb]) (htb : s2.store.get cb = .valtype (kVal t)) :
    ((elabAt (configWith fr false) (n + 2) (callAt f cinfo chints a b info hints)).run env).run
        s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b']) ⟨#[s2.store.nodes.size], info⟩
          hints, { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) := by
  have hT : (kVal t).typ = .i32 ∨ (kVal t).typ = .i64 := by cases t <;> simp [Convert.numType]
  have hck : ∀ (x : Instr Loc) (σ : State), KCallArg x.desc → ∀ h,
      ∀ ck ∈ (configWith fr false).checked,
      ((ck h (kVal t) x).run env).run σ = .ok (none, σ) := by
    intro x σ hx h
    rcases x with ⟨d, i, hs⟩
    exact checked_decline fr h (kVal t) d i hs env σ hx
  exact elabAt_call fr (n + 1) f cinfo chints a b info hints env s s1 s2 t a' b' hloc hsig htg
    (elabCheckedAt_settled fr n (kVal t) hT a env s s1 a' ca (hck a s hpa) ha hca hta)
    (elabCheckedAt_settled fr n (kVal t) hT b env s1 s2 b' cb (hck b s1 hpb) hb hcb htb)
    (KCallArg.not_labelled hpa) (KCallArg.not_labelled hpb)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab
