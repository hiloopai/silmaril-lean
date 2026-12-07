module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab

@[expose] public section

/-! # Declared locals: declarations, writes and reads of arbitrary bound locals

This is the second stage toward `Task.lowerD`. It gives per-statement production elaboration and
lowering for the three statement kinds of a `DFn` body, at any source locations. The bound
local is given directly (its binding `l` and its type `T`), so these are not limited to
parameters.

* `elabAt_declShaped`: `let x_k: T;` elaborates to `typedDeclAt j`. It makes one fresh cell
  holding `T` and binds `x_k` to it. An integer local is not marked uninitialized, so
  `uninit` is unchanged.
* `elabAt_setLocal`: `x_k = v`, for any bound local `x_k` holding `T` and a value shaped as `e`
  (reading only the parameters, `LocalsTyped`). It elaborates to `e.typedSetAt j c`:
  * the value is checked against `T`;
  * the store grows by `e.leaves`, as in `elabAt_setShaped`;
  * `x_k`'s cell is removed from `uninit`, and the result says so explicitly.
  The fuel is `n + 3` for `e.depth ≤ n`, as for parameter writes.
* `elabAt_getLocal`: the read `x_k` of an initialized bound local holding `T`. It elaborates to
  `typedGetAt j c`, with one fresh cell holding `T`.
* `lowerAt_typedSetLocal` / `lowerAt_typedGetLocal`: for a local bound to `w` in the lowering
  state, the write lowers to the value's code then `local.set $w`, and the read to
  `local.get $w`. The state is unchanged in both cases.
* `setLocal_of_reloc` / `getLocal_of_reloc`: statements relocation-equal to the decompiler's
  `(DStmt.set k a).wax t` and `(DStmt.read k).wax t` have these shapes, with no hints.

**Not covered here:** the sequence of a `DFn` body (declarations, writes, read) through
`seqWith`, the function entry, and `Task.lowerD`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **One declaration** `let x_k: T;`. -/
theorem elabAt_declShaped (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {k : Nat}
    {j : Instr Loc} (hsh : DeclShaped t k j) (n : Nat) (s : State) :
    ∃ x : Ident, x.desc = Convert.localName k ∧
      ((elabAt cfg (n + 1) j).run env).run s =
        .ok (typedDeclAt j,
          { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                   locals := (Convert.localName k,
                     ⟨(s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).1,
                       x.loc⟩) :: s.locals }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.elabAt_declShaped cfg env t hsh n s

/-- **A write to any bound local.** -/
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
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.elabAt_setLocal fr cd env t hsh n hd s hs hds
    l hl hlt

/-- **A read of any initialized bound local.** -/
theorem elabAt_getLocal (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {k : Nat}
    {j : Instr Loc} (hsh : GetLocal k j) (n : Nat) (s : State) (l : LocalInfo)
    (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype ⟨Convert.numType (.int t), none⟩)
    (hlu : l.cell ∉ s.uninit) :
    ((elabAt cfg (n + 1) j).run env).run s =
      .ok (typedGetAt j s.store.nodes.size,
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.elabAt_getLocal cfg env t hsh n s l hl hlt hlu

/-- **Lowering a typed write** to a local bound to `w`. -/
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
        st = .ok (e.tcode t ++ [.localSet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.lowerAt_typedSetLocal lanes T st t hloc n e x v
    info hints hx w hw hhs c hd hs hty hh

/-- **Lowering a typed read** of a local bound to `w`. -/
theorem lowerAt_typedGetLocal (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (n : Nat) {k : Nat} (x : Ident) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k) (w : String)
    (hw : st.locals.lookup (Convert.localName k) = some w)
    (hhs : Lower.Hints.isEmpty hints = true) (c : Nat) :
    ((Lower.lowerAt lanes (n + 1) (typedGetAt (.mk (.get x) info hints) c)).run T).run st =
      .ok ([.localGet (.id w)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.lowerAt_typedGetLocal lanes T st n x info hints
    hx w hw hhs c

/-- A relocated write to any local is `SetLocal`. -/
theorem setLocal_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (e : OpTree)
    (he : e.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.set k e).wax t)) : e.SetLocal k j :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.setLocal_of_reloc l t k e he j h

/-- A relocated read of any local is `GetLocal`. -/
theorem getLocal_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Nat) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((DStmt.read k).wax t)) : GetLocal k j :=
  Proofs.Wasm.Wax.Full.Decompile.ParamDLocalElab.getLocal_of_reloc l t k j h

end Silmaril.Wasm.Wax.Full.Decompile.Param
