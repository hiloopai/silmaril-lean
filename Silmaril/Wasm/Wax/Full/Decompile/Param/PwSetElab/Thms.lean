module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwSetElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtText.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab

@[expose] public section

/-! # One parameter write: production elaboration and lowering, at any source locations

These are the per-statement facts for the parameter-write profile (`pwMod t ws e`, with
`Task.lowerPw` open). Each write `x_k = v` has an operator-tree value `v`.

* `elabCheckedAt_shaped`: with the production configuration `Elab.configWith fr cd`, checking a
  shaped tree against its own integer type gives exactly what synthesis gives (`elabAt_shaped`).
  The configuration's check modes (control, gc, handlers) all decline a `get` or `binOp` tree.
* `elabAt_setShaped`: **one write.** The dispatcher elaborates `x_k = v` to `e.typedSetAt j c`:
  * it resolves `x_k` to its parameter;
  * it checks the value against the parameter's type;
  * the store grows by `e.leaves`, with the same store facts as `elabAt_shaped`;
  * nothing else in the state changes. The parameter is already initialized, so `uninit` is
    unchanged.
* `lowerAt_typedSetAt_code`: **its lowering.** Production `lowerAt` on the typed write emits
  `e.tcode t ++ [local.set $x_k]` and keeps the lowering state. The premises are the typing
  facts of `lowerAt_typedAt_code` and empty hints on the `set` node.
* `setShaped_of_reloc`: a statement equal up to locations to the decompiler's write
  `(GStmt.setTree k e).toB.wax t` is such a write, with empty hints throughout.

**Fuel.** The write costs two dispatcher units above its value (the `set`, then the check
position), so `elabAt` needs fuel `n + 3` for `e.depth ≤ n`. At the production fuel
`dispatchFuel = 100000`, a write's value needs `e.depth ≤ 99997`.

**Not covered here:** statement sequencing (`seqWith`) over several writes and the value, the
function body, and `Task.lowerPw`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **Check position on a shaped tree** equals synthesis, with the production configuration. -/
theorem elabCheckedAt_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (n : Nat)
    (hd : e.depth ≤ n) (s : State) (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩)
    (hds : StoreDesc s.store) :
    ∃ st', ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩ i).run
        env).run s = .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab.elabCheckedAt_shaped fr cd env t hsh n hd s hs
    hds

/-- **One parameter write**, elaborated by the production dispatcher. -/
theorem elabAt_setShaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {k : Fin 2} {e : OpTree} {j : Instr Loc}
    (hsh : e.SetShaped k j) (n : Nat) (hd : e.depth ≤ n) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab.elabAt_setShaped fr cd env t hsh n hd s hs hds

/-- **Lowering one typed write**: the value's code, then `local.set $x_k`. -/
theorem lowerAt_typedSetAt_code (lanes : List Lower.LowerLane) (T : Typing) (st : Lower.LState)
    (t : Silmaril.Wasm.IntType)
    (hloc : ∀ k : Fin 2,
      st.locals.lookup (Convert.localName k.val) = some (Convert.localName k.val))
    (n : Nat) {k : Fin 2} (e : OpTree) (x : Ident) (v : Instr Loc) (info : Loc) (hints : Hints)
    (hx : x.desc = Convert.localName k.val) (hhs : Lower.Hints.isEmpty hints = true)
    (c : Nat) (hd : e.depth < n) (hs : e.Shaped v) (hty : e.TypedInt T t v c)
    (hh : e.NoHints v) :
    ((Lower.lowerAt lanes (n + 1) (e.typedSetAt (.mk (.set x none v) info hints) c)).run T).run
        st = .ok (e.tcode t ++ [.localSet (.id (Convert.localName k.val))], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab.lowerAt_typedSetAt_code lanes T st t hloc n e x
    v info hints hx hhs c hd hs hty hh

/-- **A relocated write** is `x_k = v` with `v` shaped as `e`, and carries no hints. -/
theorem setShaped_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (k : Fin 2) (e : OpTree)
    (he : e.NoRot) (j : Instr Loc)
    (h : relocInstr l j = relocInstr l ((GStmt.setTree k.val e).toB.wax t)) :
    ∃ x v info hints, j = .mk (.set x none v) info hints ∧
      x.desc = Convert.localName k.val ∧ e.Shaped v ∧ Lower.Hints.isEmpty hints = true ∧
      e.NoHints v :=
  Proofs.Wasm.Wax.Full.Decompile.ParamPwSetElab.setShaped_of_reloc l t k e he j h

end Silmaril.Wasm.Wax.Full.Decompile.Param
