module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesDescent

/-! # One dispatcher step on located `KTree` nodes, for any recursion

Each theorem is **one** step of the production dispatcher, `Elab.elabDescWith` (or
`Elab.elabCheckedDescWith` in check position), for **arbitrary** recursions `ei` (plain) and `ec`
(check position). The hypotheses say what `ei` / `ec` return on the step's operands, and the
conclusion is the step's result. No fuel is involved. These are the step obligations of an
induction along a syntax class with a measure. At fuel `n + 1` they specialize to
`elabAt cfg (n + 1)` with `ei := elabAt cfg n`, `ec := elabCheckedAt cfg n` (`Tests`).

Where each step recurses:
* `descStep_get` (a parameter read `x`) and `descStep_int` (a literal `n`): nowhere;
* `descStep_neg` (`-n`): `ei` on `n`;
* `descStep_i64cast` (`(v : i64)`): every lane declines the ascription, then `ei v`;
* `descStep_binOp` (`a op b`): `ei a`, `ei b`;
* `descStep_rot_flex` (`a.rotl(b)`, `a.rotr(b)`): the method lane runs `ei a` and `ei b`;
* `descStep_call` (a direct call `f(a, b)`): every lane before the calls lane declines. The calls
  lane classifies `f` as a direct callee, because no local is named `f` and `env` gives it the
  signature `kSig t = (T, T) → T`. It does not elaborate `f`, and it runs `ec (kVal t)` on `a`
  and `b`. The arguments are **any** instructions that are not labelled; nothing here is specific
  to `KTree` arguments;
* `checkedDescStep_flex` (check position on a `KCallArg`): the check modes decline, `ei` runs on
  the **same** instruction, then the check sets a flexible cell (`.number` / `.int`) to `T`.

So every recursion is on a proper subterm, except the check position's use of `ei` on the same
instruction. A lane that re-dispatches a constructed instruction (a `tailCall` as a `call`) is
not among these steps. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

theorem descStep_get (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (x : Ident) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s : State) (l : LocalInfo) (t : IValType)
    (hl : s.locals.lookup x.desc = some l) (ht : s.store.get l.cell = .valtype t)
    (hu : l.cell ∉ s.uninit) :
    ((elabDescWith cfg ei ec (.mk (.get x) info hints)).run env).run s =
      .ok (.mk (.get x) (annot #[s.store.nodes.size] info) hints,
        { s with store := (s.store.make (.valtype t)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_get cfg ei ec x info hints env s
    l t hl ht hu

theorem descStep_int (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (s : String) (info : Loc) (hints : Hints) (env : ModuleEnv) (st : State) (v : InferredType)
    (ht : Literal.intType s = v) (hv : v = .number ∨ v = .largeInt) :
    ((elabDescWith cfg ei ec (.mk (.int s) info hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], info⟩ hints,
        { st with store := (st.store.make v).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_int cfg ei ec s info hints env st
    v ht hv

theorem descStep_neg (cfg : Config)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (op : Located UnOp) (a : Instr Loc) (info : Loc)
    (hints : Hints) (env : ModuleEnv) (s s1 : State) (a' : TypedInstr) (c : Nat)
    (hop : op.desc = .neg)
    (ha : ((ei a).run env).run s = .ok (a', s1)) (hc : a'.info.cells = #[c])
    (hv : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabDescWith cfg ei ec (.mk (.unOp op a) info hints)).run env).run s =
      .ok (.mk (.unOp op a') ⟨#[c], info⟩ hints, s1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_neg cfg ei ec op a info hints env
    s s1 a' c hop ha hc hv

theorem descStep_i64cast (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (b : BitVec 64) (lo lop li lc : Loc) (env : ModuleEnv) (s s1 : State) (v' : TypedInstr)
    (c : Nat)
    (hv : ((ei (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hc : v'.info.cells = #[c])
    (ht : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabDescWith (configWith fr false) ei ec (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[s1.store.nodes.size], lc⟩ {},
        { s1 with store := ((s1.store.set c (.valtype i64)).make (.valtype i64)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_i64cast fr ei ec b lo lop li lc
    env s s1 v' c hv hc ht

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
          (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_binOp cfg ei ec op a b info hints
    env s s1 s2 a' b' ca cb T o hop hT ha hca hb hcb hta htb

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
      (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_rot_flex fr ei ec ia ib m finfo
    fhints info hints env s s1 s2 a' b' ca cb T hm hT ha hca hta1 hb hcb hta htb

theorem descStep_call (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (f : Ident) (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((ec (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((ec (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((elabDescWith (configWith fr false) ei ec
        (.mk (.call (.mk (.get f) cinfo chints) [a, b]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b'])
          ⟨#[s2.store.nodes.size], info⟩ hints,
        { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.descStep_call fr ei ec f cinfo chints a b
    info hints env s s1 s2 t a' b' hloc hsig htg ha hb hla hlb

theorem checkedDescStep_flex (fr : List (String × String × Bool))
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (T : IValType) (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv)
    (s s' : State) (x' : TypedInstr) (c : Nat) (hx0 : KCallArg x.desc)
    (hx : ((ei x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : TorFlex T (s'.store.get c)) :
    ((elabCheckedDescWith (configWith fr false) ei ec T x).run env).run s =
      .ok (x', { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesDescent.checkedDescStep_flex fr ei ec T hT x env s
    s' x' c hx0 hx hc ht

end Silmaril.Wasm.Wax.Full.Decompile.Param
