module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody

@[expose] public section

/-! # A declared-local body with `LTree` writes and value: elaborated and lowered

This is the declared-local operand extension's body stage, stated against #9369's `LTree`
interface. The body is `ds ++ js ++ [i]`:
* `ds`: the declarations `let x_k: T;`, `k = 2, …, nl + 1` (`DeclShaped`, #9313);
* `js`: writes `x_k = v` to visible locals, `k < 2 + nl`, whose values are `LTree (2 + nl)`;
* `i`: the final value, an `LTree (2 + nl)`.

Every leaf may read any local: a parameter or a declared local. All locations are arbitrary.

* `elabAt_setLocalL` and `lowerAt_typedSetLocalL`: one `LTree` write, elaborated and lowered (to
  the value's code, then `local.set $w`).
* `seqWith_dl`: the statement sequencer from the body invariant `DInv t 2 base s` (#9321). It
  returns the typed declarations, the typed writes `ltTypedSets ws js (c + nl)` and the typed
  value, with the value's cell as the stack. Each leaf's initialization premise
  (`LocalsTypedN`, #9338's read premise) comes from `DInv`, which keeps `uninit` empty.
* `elabFuncWith_dl`: `Elab.run` of production `elabFuncWith` with parameters `x_0, x_1 : t`.
* `mapM_dl_code`: production lowering from the `treeSign t` entry state. The declarations give no
  code and allocate `x_2, …, x_{nl+1}` (#9313). Each write gives `tcode ++ [local.set $x_k]`, and
  the value gives `e.tcode t`.
* `setLocalL_of_reloc`: a relocated `LTree` write has this shape, with no hints.

**Bounds:** rotation-free (relocation); a write's value needs `depth ≤ 99997` to elaborate and
`< 99999` to lower; the value needs `depth ≤ 99999` to elaborate and `< 100000` to lower. The
profile structure and the located-driver `Task` composition follow once the profile is fixed. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **One `LTree` write** to a bound local holding `T`. -/
theorem elabAt_setLocalL (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {m k : Nat} {e : LTree m} {j : Instr Loc}
    (hsh : e.SetLocal k j) (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTypedN s ⟨Convert.numType (.int t), none⟩ m) (hds : StoreDesc s.store)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.elabAt_setLocalL fr cd env t hsh n hd s hs hds
    l hl hlt

/-- **Lowering a typed `LTree` write.** -/
theorem lowerAt_typedSetLocalL (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType) {m : Nat}
    (hloc : ∀ k : Fin m,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) {k : Nat} (e : LTree m) (x : Ident) (v : Instr Loc) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true)
    (c : Nat) (hd : e.depth < n) (hs : e.Shaped v) (hty : e.TypedInt T t v c)
    (hh : e.NoHints v) :
    ((Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run
        st = .ok (e.tcode t ++ [.localSet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.lowerAt_typedSetLocalL lanes T st t hloc n e x v
    info hints hx w hw hhs c hd hs hty hh

/-- A relocated `LTree` write is `SetLocal`. -/
theorem setLocalL_of_reloc (l : Loc) (k : Nat) {m : Nat} (e : LTree m) (he : e.NoRot)
    (j : Instr Loc) (h : relocInstr l j = relocInstr l
      (Convert.mk (.set (Convert.ident (Convert.localName k)) none e.wax))) :
    e.SetLocal k j :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.setLocalL_of_reloc l k e he j h

/-- **The statement sequencer** on declarations, `LTree` writes and an `LTree` value. -/
theorem seqWith_dl (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (base : Nat)
    (s : State) (hI : DInv t 2 base s) :
    ∃ σ', ((seqWith (elabWith (configWith fr cd)) (ds ++ js ++ [i]) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ ltTypedSets ws js (s.store.nodes.size + nl) ++
            [e.typedAt i (s.store.nodes.size + nl + ltLeaves ws)],
          #[e.cell (s.store.nodes.size + nl + ltLeaves ws)], true), σ') ∧
      σ'.store.nodes.size = s.store.nodes.size + nl + ltLeaves ws + e.leaves ∧
      StoreInv σ'.store base (dInvT t) ∧ Ext s.store σ'.store ∧
      σ'.store.get (e.cell (s.store.nodes.size + nl + ltLeaves ws)) = .valtype (dInvT t) ∧
      σ'.labels = s.labels :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.seqWith_dl fr cd env t nl ws e ds js i hds hjs
    hw hsh hd tr base s hI

/-- **The production function elaboration** of the body. -/
theorem elabFuncWith_dl (fr : List (String × String × Bool)) (cd : Bool) (fenv : ModuleEnv)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997) (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr cd)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ ltTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + ltLeaves ws)], st) ∧
      st.nodes.size = 3 + nl + ltLeaves ws + e.leaves ∧ StoreInv st 3 (dInvT t) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.elabFuncWith_dl fr cd fenv t nl ws e ds js i hds
    hjs hw hsh hd loc x0 x1 hx0 hx1

/-- **Lowering the typed body** from the function-entry state. -/
theorem mapM_dl_code (lanes : List Lower.LowerLane) (S : Store) (info : TypeInfo)
    (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js)
    (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth < 99999) (hsh : e.Shaped i) (hnh : e.NoHints i)
    (hd : e.depth < Lower.dispatchFuel)
    (hinv : StoreInv S 3 (dInvT t)) (hsize : 3 + nl + ltLeaves ws + e.leaves ≤ S.nodes.size) :
    (((ds.map typedDeclAt ++ ltTypedSets ws js (3 + nl) ++
        [e.typedAt i (3 + nl + ltLeaves ws)]).mapM (Lower.lowerWith lanes)).run ⟨S, info⟩).run
        (Fragment.lowerEntry none (treeSign t).params) =
      .ok (ds.map (fun _ => []) ++ (ws.map (fun w => w.2.tcode t ++
            [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++ [e.tcode t]),
        declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeBody.mapM_dl_code lanes S info t nl ws e ds js i hds
    hjs hw hsh hnh hd hinv hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
