module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLitElab

/-! # Literal leaves and flexible cells in production elaboration

These steps let `KTreesBodyElab` cover literals. All of them are about production `Elab.elabAt` /
`elabCheckedAt` (under `Elab.configWith fr false` where lanes are offered).

* `elabAt_kLit`: a located literal `kLitAt t b …` at fuel `n + 1` with `litDepth t b ≤ n`. It
  returns `litTypedOf` with cells from the store size `k`, and the store grows by `litCells t`.
  - An `i32` literal is one fresh cell holding `.number`, the only exception in its region. A
    negation reuses that cell.
  - An `i64` literal is ascribed, so the literal's root is set to `i64` and the result cell
    `k + 1` holds `i64`. Nothing in its region stays flexible.
* `elabAt_binOp_flex` and `elabAt_rot_flex`: an infix operator or rotation whose operands are typed
  `T` or flexible (`TorFlex`). Either the store is unchanged (both operands `T` and the operator
  additive), or the operand cells are merged at `T`, or at a flexible type when both are flexible.
* `elabCheckedAt_flex`: check position sets a flexible operand's root to `T`.
* `checkValues_flex`: the function end's result check does the same.
* `storeInvS_nil`: with no exceptions, `StoreInvS` is `StoreInv`.
* `elabAt_i64Lit_cast`: the `i64` ascription step on its own, at an arbitrary state. If the inner
  literal `intLitAt64 b …` elaborates at fuel `n` to a single cell holding `.number` or
  `.largeInt`, then `i64LitAt b …` at fuel `n + 1` returns the typed cast. The literal's root is
  set to `i64`, and one fresh `i64` result cell is made.
* `kLitAt_i64`: the located `i64` literal `kLitAt .i64 b …` is `i64LitAt b …`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile


theorem storeInvS_nil (st : Store) (base : Nat) (T : IValType) :
    StoreInvS st base T [] ↔ StoreInv st base T :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.storeInvS_nil st base T

theorem elabAt_kLit (fr : List (String × String × Bool)) (n : Nat) (t : Silmaril.Wasm.IntType)
    (b : BitVec t.width) (lo lop li lc : Loc) (hn : litDepth t b ≤ n) (env : ModuleEnv)
    (s : State) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr false) (n + 1) (kLitAt t b lo lop li lc)).run env).run s =
        .ok (litTypedOf (kLitAt t b lo lop li lc) s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + litCells t ∧
      StoreInvS st' s.store.nodes.size (kVal t) [st'.find (s.store.nodes.size + litCells t - 1)] ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.elabAt_kLit fr n t b lo lop li lc hn env s hds

theorem elabAt_binOp_flex (cfg : Config) (n : Nat) (op : Located BinOp) (a b : Instr Loc)
    (info : Loc) (hints : Hints) (env : ModuleEnv) (s s1 s2 : State) (a' b' : TypedInstr)
    (ca cb : Nat) (T : IValType) (o : Silmaril.Wasm.IntBinOp)
    (hop : Convert.intBinOp o = some op.desc) (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt cfg n a).run env).run s = .ok (a', s1)) (hca : a'.info.cells = #[ca])
    (hb : ((elabAt cfg n b).run env).run s1 = .ok (b', s2)) (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ st'', ((elabAt cfg (n + 1) (.mk (.binOp op a b) info hints)).run env).run s =
        .ok (.mk (.binOp op a' b') (annot #[ca] info) hints, { s2 with store := st'' }) ∧
      ((st'' = s2.store ∧ s2.store.get ca = .valtype T ∧ s2.store.get cb = .valtype T) ∨
        ∃ v, st'' = s2.store.merge ca cb v ∧ TorFlex T v ∧
          (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.elabAt_binOp_flex cfg n op a b info hints env s
    s1 s2 a' b' ca cb T o hop hT ha hca hb hcb hta htb

theorem elabAt_rot_flex (fr : List (String × String × Bool)) (n : Nat) (ia ib : Instr Loc)
    (m : Ident) (finfo : Loc) (fhints : Hints) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (a' b' : TypedInstr) (ca cb : Nat) (T : IValType)
    (hm : m.desc = "rotl" ∨ m.desc = "rotr") (hT : T.typ = .i32 ∨ T.typ = .i64)
    (ha : ((elabAt (configWith fr false) n ia).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta1 : TorFlex T (s1.store.get ca))
    (hb : ((elabAt (configWith fr false) n ib).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb])
    (hta : TorFlex T (s2.store.get ca)) (htb : TorFlex T (s2.store.get cb)) :
    ∃ v, ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.structGet ia m) finfo fhints) [ib]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.structGet a' m) ⟨#[], finfo⟩ {}) [b']) ⟨#[ca], finfo⟩ {},
        { s2 with store := s2.store.merge ca cb v }) ∧ TorFlex T v ∧
      (s2.store.get ca = .valtype T ∨ s2.store.get cb = .valtype T → v = .valtype T) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.elabAt_rot_flex fr n ia ib m finfo fhints info
    hints env s s1 s2 a' b' ca cb T hm hT ha hca hta1 hb hcb hta htb

theorem elabCheckedAt_flex (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv) (s s' : State)
    (x' : TypedInstr) (c : Nat) (hx0 : KCallArg x.desc)
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : TorFlex T (s'.store.get c)) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s =
      .ok (x', { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.elabCheckedAt_flex fr n T hT x env s s' x' c
    hx0 hx hc ht

theorem checkValues_flex (h : Hooks) (loc : Loc) (v r : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (env : ModuleEnv) (s : State)
    (hr : s.store.get r = .valtype T) (hv : FlexInt (s.store.get v)) :
    ((checkValues h loc #[v] #[r]).run env).run s =
      .ok ((), { s with store := s.store.set v (.valtype T) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.checkValues_flex h loc v r T hT env s hr hv

/-- **The `i64` ascription step**, at an arbitrary state: no lane claims the cast, and
`typeConversion` sets the literal's root to `i64` and makes the result cell. -/
theorem elabAt_i64Lit_cast (fr : List (String × String × Bool)) (n : Nat) (b : BitVec 64)
    (lo lop li lc : Loc) (env : ModuleEnv) (s s1 : State) (v' : TypedInstr) (c : Nat)
    (hv : ((elabAt (configWith fr false) n (intLitAt64 b lo lop li)).run env).run s = .ok (v', s1))
    (hc : v'.info.cells = #[c])
    (ht : s1.store.get c = .number ∨ s1.store.get c = .largeInt) :
    ((elabAt (configWith fr false) (n + 1) (i64LitAt b lo lop li lc)).run env).run s =
      .ok (.mk (.cast v' (.ascribed .i64)) ⟨#[s1.store.nodes.size], lc⟩ {},
        { s1 with store := ((s1.store.set c (.valtype i64)).make (.valtype i64)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.elabAt_i64Lit_cast fr n b lo lop li lc env s
    s1 v' c hv hc ht

/-- The located `i64` literal is `i64LitAt`. -/
theorem kLitAt_i64 (b : BitVec 64) (lo lop li lc : Loc) :
    kLitAt .i64 b lo lop li lc = i64LitAt b lo lop li lc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.kLitAt_i64 b lo lop li lc

end Silmaril.Wasm.Wax.Full.Decompile.Param
