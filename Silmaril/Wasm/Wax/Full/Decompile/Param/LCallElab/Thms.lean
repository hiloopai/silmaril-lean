module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallElab

@[expose] public section

/-! # Production elaboration of located `LCTree` bodies

**Expressions** (`LCTree.elabAt_shaped`). Production `elabAt` at any fuel `n + 1` with
`n ≥ e.elabDepth` turns a located expression shaped as `e : LCTree t m` into `e.typedAt i c`,
with cells numbered from the store's size `c`. The premises:
* every local `x_k`, `k < m`, is bound to an initialized cell of the function's width
  (`LocalsTypedN`);
* every call target `j` has the tree's width (`e.callsOk ws`), and the environment gives it the
  signature `(t, t) → t` (`hsig`);
* no function name is bound as a local, so a callee resolves to the function.
The new region satisfies the flexible invariant `StoreInvS` (`KTreesLitElab`): every cell holds
the width's type, except that the root may still be a flexible integer literal type.

**Writes** (`LCTree.elabAt_setLocal`). `x_k = v`, with `x_k` bound to a cell of the width, checks
`v` against that type. The check settles the root, so the region satisfies `StoreInv` and the
local is initialized.

**The function** (`elabFuncWith_lc_total`). Production `elabFuncWith`, as `LCFnBody` runs it, on the
statements `let x_2; …; let x_{nl+1}`, then the writes, then the value. It returns the declared
locals' typed declarations, the typed writes and the typed value, with cells numbered from `3`,
and a store satisfying `StoreInv … 3`. Neither the writes nor the value require
a depth bound. The induction along `nestDepth` covers the structural fallback and the
ordinary dispatcher steps. The earlier bounded statements remain available. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The dispatcher on a shaped `LCTree`.** The only flexible root left is the tree's own. -/
theorem LCTree.elabAt_shaped {t : Silmaril.Wasm.IntType} {m : Nat}
    (fr : List (String × String × Bool)) (env : ModuleEnv) (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {e : LCTree t m} {i : Instr Loc} (hsh : e.Shaped i) (hc : e.callsOk ws = true) :
    ∀ n, e.elabDepth ≤ n → ∀ s, LocalsTypedN s (kVal t) m → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t) [st'.find (e.cell s.store.nodes.size)] ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  fun n _ =>
    Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabAt_shaped fr env ws hsig hsh hc (n + 1)

/-- **A write `x_k = v`** to a bound local of the width: the value is checked against the
local's type, settling its root. -/
theorem LCTree.elabAt_setLocal {t : Silmaril.Wasm.IntType} {m : Nat}
    (fr : List (String × String × Bool)) (env : ModuleEnv) (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {k : Nat} {e : LCTree t m} {j : Instr Loc} (hsh : e.SetLocal k j)
    (hc : e.callsOk ws = true) (n : Nat) (hd : e.elabDepth ≤ n) (s : State)
    (hs : LocalsTypedN s (kVal t) m) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype (kVal t)) :
    ∃ st', ((elabAt (configWith fr false) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.cellCount ∧
      StoreInv st' s.store.nodes.size (kVal t) ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  have _ := hd
  exact Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabAt_setLocal fr env ws hsig hsh hc
    (n + 2) s hs hds hnl l hl hlt

/-- **The function entry** of a declared-local body with `LCTree` writes and value. -/
theorem elabFuncWith_lc_total {t : Silmaril.Wasm.IntType} (fr : List (String × String × Bool))
    (fenv : ModuleEnv) (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + lcCells ws)], st) ∧
      st.nodes.size = 3 + nl + lcCells ws + e.cellCount ∧ StoreInv st 3 (kVal t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabFuncWith_lc_total fr fenv ws0 hsig nl ws e ds js
    i hds hjs hw hsh hc loc x0 x1 hx0 hx1

/-- Compatibility with the earlier depth-bounded function statement. -/
theorem elabFuncWith_lc {t : Silmaril.Wasm.IntType} (fr : List (String × String × Bool))
    (fenv : ModuleEnv) (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + lcCells ws)], st) ∧
      st.nodes.size = 3 + nl + lcCells ws + e.cellCount ∧ StoreInv st 3 (kVal t) := by
  have _ := hd
  exact elabFuncWith_lc_total fr fenv ws0 hsig nl ws e ds js i hds hjs
    (fun w h => (hw w h).1) hsh hc loc x0 x1 hx0 hx1

/-- The value cell of a tree lies among the tree's own cells. -/
theorem LCTree.cell_range {t : Silmaril.Wasm.IntType} {n0 : Nat} (c : LCTree t n0) (k : Nat) :
    k ≤ c.cell k ∧ c.cell k < k + c.cellCount :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.cell_range c k

/-- The typed tree of a shaped instruction is annotated with exactly its value cell. -/
theorem LCTree.typedAt_cells {t : Silmaril.Wasm.IntType} {n0 : Nat} {c : LCTree t n0}
    {i : Instr Loc} (h : c.Shaped i) (k : Nat) : (c.typedAt i k).info.cells = #[c.cell k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.typedAt_cells h k

end Silmaril.Wasm.Wax.Full.Decompile.Param
