module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab

@[expose] public section

/-! # `LTree` operands: production elaboration, typing and lowering, at any source locations

These are the declared-local lowering lane's witnesses for `LTree` operands (#9369): integer
operator trees whose leaves are any of `n` locals. They are stated against the stable `LTree.wax`
and `LTree.tcode`, and mirror the `OpTree` witnesses with parameter leaves replaced by bound
locals.

* `elabAt_shapedL`: production `elabAt cfg (n + 1)` on an `i` shaped as `e` (`e.wax` up to
  locations and hints), with `e.depth ≤ n`, returns `e.typedAt i c` and grows the store by
  `e.leaves`, with `StoreInv` and prefix facts. Its premise, `LocalsTypedN s t m`, is that every
  `x_k`, `k < m`, is bound to an initialized cell holding `t`. That is exactly the initialization
  premise of a read (#9338) for every leaf, so a leaf is a parameter or a declared local alike.
* `typedInt_of_storeInvL`: `StoreInv` on the elaborated store gives the `TypedInt` facts.
* `lowerAt_typedAt_codeL`: production `lowerAt` on the typed tree emits `e.tcode t` (post-order,
  `local.get $x_k` at a leaf) from any lowering state binding every `x_k`, `k < m`, to itself,
  and keeps the state.
* `shaped_of_reloc` / `noHints_of_reloc`: a body equal up to locations to a rotation-free `e.wax`
  is shaped as `e` and carries no hints.

**Bounds:** rotation-free (`NoRot`) for the relocation lemmas; `e.depth ≤ n` at fuel `n + 1` to
elaborate; `e.depth < n` to lower at fuel `n`. **Not covered here:** the declared-local body with
`LTree` writes and the located-driver composition. Those come next, against the same
definitions. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem LTree.cell_range {n : Nat} (e : LTree n) (c : Nat) :
    c ≤ e.cell c ∧ e.cell c < c + e.leaves :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.cell_range e c

theorem LTree.typedAt_cells {n : Nat} {e : LTree n} {i : Instr Loc} (h : e.Shaped i) (c : Nat) :
    (e.typedAt i c).info.cells = #[e.cell c] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.typedAt_cells h c

theorem LocalsTypedN.transfer {s : State} {t : IValType} {n : Nat} (h : LocalsTypedN s t n)
    (hd : StoreDesc s.store) (st' : Store) (hsize : s.store.nodes.size ≤ st'.nodes.size)
    (hagree : ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]?) :
    LocalsTypedN { s with store := st' } t n :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.localsTypedN_transfer h hd st' hsize hagree

/-- **Production elaboration of a shaped `LTree`**, every leaf a bound initialized local. -/
theorem elabAt_shapedL (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {m : Nat} {e : LTree m} {i : Instr Loc}
    (hsh : e.Shaped i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTypedN s t m → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.elabAt_shapedL cfg env t ht hsh

/-- `StoreInv` on the elaborated store gives the lowering's typing facts. -/
theorem typedInt_of_storeInvL (T : Typing) (t : Silmaril.Wasm.IntType) (base : Nat) {m : Nat}
    (e : LTree m) (i : Instr Loc) (c : Nat)
    (hs : e.Shaped i) (hi : StoreInv T.store base ⟨Convert.numType (.int t), none⟩)
    (hbase : base ≤ c) (hsize : c + e.leaves ≤ T.store.nodes.size) :
    e.TypedInt T t i c :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.typedInt_of_storeInvL T t base e i c hs hi hbase
    hsize

/-- **Production lowering of a typed `LTree`** to `e.tcode t`. -/
theorem lowerAt_typedAt_codeL (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType) {m : Nat}
    (hloc : ∀ k : Fin m,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) (e : LTree m) (i : Instr Loc) (c : Nat) (hd : e.depth < n) (hs : e.Shaped i)
    (hty : e.TypedInt T t i c) (hh : e.NoHints i) :
    ((Lower.lowerAt lanes n (e.typedAt i c)).run T).run st = .ok (e.tcode t, st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.lowerAt_typedAt_codeL lanes T st t hloc n e i c
    hd hs hty hh

/-- A relocated rotation-free tree is shaped. -/
theorem LTree.shaped_of_reloc (l : Loc) {m : Nat} (e : LTree m) (he : e.NoRot) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : e.Shaped i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.shaped_of_reloc l e he i h

/-- A relocated rotation-free tree carries no hints. -/
theorem LTree.noHints_of_reloc (l : Loc) {m : Nat} (e : LTree m) (i : Instr Loc) (he : e.NoRot)
    (h : relocInstr l i = relocInstr l e.wax) : e.NoHints i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLTreeElab.noHints_of_reloc l e i he h

end Silmaril.Wasm.Wax.Full.Decompile.Param
