module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry

@[expose] public section

/-! # Production function elaboration of rotation-free operator-tree bodies

This closes the function entry over the dispatcher results of `OpTreeElab` and
`OpTreeElabInt`.

* `elabFuncWith_noRot`: for every rotation-free tree `e` (the capped form keeps the former
  premise `e.depth ≤ 99999`; `elabFuncWith_noRot_total` drops it), production
  `Elab.run fenv (elabFuncWith cfg [(x_0, vt), (x_1, vt)] [vt] [e.wax] loc none)`, with
  `vt = numType (int t)`, returns exactly `[e.typed 3]` together with some store. This holds
  for every `cfg` and `fenv`. Cells 0 and 1 are the parameters, cell 2 is the result, and the
  tree's cells start at 3.
* `elabFuncWithBody_tree`: the body continuation, from any state where the parameters are
  typed, the store is downward-linked, and the result cell is typed.
* `seqWith_tree` and `seqWith_single`: one `seqWith` iteration on a statement with no holes, no
  block arguments, not trailing-classified (so the check modes are never consulted), not
  stack-polymorphic and not inline. `holeEvents_wax_noHole`: `e.wax` has no hole.

**Arbitrary source locations.** For an `i` that is `e.wax` up to locations (`OpTree.Shaped`;
`OpTree.shaped_of_reloc` gives this from `relocInstr l i = relocInstr l e.wax`):
* `elabAt_shaped`: the dispatcher returns `e.typedAt i c`, which keeps `i`'s locations and
  hints. The store facts are those of `elabAt_noRot`.
* `elabFuncWith_shaped`: `elabFuncWith` with parameter identifiers `x0` and `x1` at any
  locations, as long as they are named `x_0` and `x_1`, returns `[e.typedAt i 3]` together
  with a concrete store `st`. It has `3 + e.leaves` nodes; the setup's parameter and result
  cells 0–2 are roots holding `valtype ⟨vt, none⟩`; and `StoreInv st 3` holds. So every
  tree cell holds that type (`find_bounds`), which is the store interface for typed lowering.
* `elabFuncWith_of_reloc`: the same, starting from a **body** `i` with
  `relocInstr l i = relocInstr l e.wax`. This is not an end-to-end parse statement: relating a
  parse of the rendered source to such a body is a separate obligation.
* `OpTree.typedAt_wax`: at the canonical input `e.wax`, `e.typedAt e.wax c = e.typed c`. This is an
  equality at that one input only. It is **not** a general location-erasure theorem: no lemma
  here says that relocating `e.typedAt i c` gives `e.typed c` for other shaped `i`.

**No depth premise.** Production `elabAt` continues at a syntax-derived budget when its fuel
runs out (`Elab.Body`, `Elab.Total`). The dispatcher step on a shaped tree is proved for any
recursion that elaborates the operands, and `Elab.elabAt_induction` along `nestDepth` lifts it to
every fuel:
* `elabAt_shaped_total`: `elabAt cfg n i` returns `e.typedAt i c` at **every** fuel `n`;
* `elabWith_shaped`: production `elabWith`, for trees of **any** depth;
* `elabFuncWith_shaped_total`, `elabFuncWith_noRot_total`: the function entry, without the
  `e.depth ≤ 99999` premise.
The capped forms (`elabFuncWith_shaped`, `elabFuncWith_noRot`, `elabFuncWith_of_reloc`, …) keep
their statements; their depth premise is no longer needed. Before the cap was removed,
production elaboration of these bodies failed exactly when `e.depth > 99999`; that is no longer
the case, so the former `elabAt_shaped_fails` and `_iff` statements are gone.

**Not covered:** `rotl`/`rotr`, which are method calls through the call lanes; agreement with
the driver's `funcStep` arguments (those come from `funcSigOf`); lowering of the typed tree;
and `Task.lowerTree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile

theorem holeEvents_wax_noHole (e : OpTree) (he : OpTree.NoRot e) :
    (holeEvents e.wax).filter (·.1) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.holeEvents_wax_noHole
    e he

theorem seqWith_single (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = false) (hpoly : stackPolymorphic j.desc = false)
    (hinl : inlineStatement j.desc = false)
    (hj : ((recur j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] trailing).run env).run s =
      .ok (([j'], #[c], true),
        { s' with holes := s.holes, blockArgs := #[], locals := s.locals, seqUninit := s'.uninit,
                  uninit := s.uninit ++ s'.uninit.filter (· ∉ s.uninit) }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.seqWith_single
    recur j trailing env s s' j' c hh hargs htr hpoly hinl hj hcells hholes hba

theorem seqWith_tree (cfg : Config) (env : ModuleEnv) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (s : State)
    (hs : LocalsTyped s T) (hds : StoreDesc s.store) :
    ∃ st', ((seqWith (elabWith cfg) [e.wax] tr).run env).run s =
        .ok (([e.typed s.store.nodes.size], #[e.cell s.store.nodes.size], true),
          { s with store := st', reachable := true, holes := s.holes, blockArgs := #[],
                   seqUninit := s.uninit,
                   uninit := s.uninit ++ s.uninit.filter (· ∉ s.uninit) }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size T ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.seqWith_tree
    cfg env T hT e he hd tr s hs hds

theorem elabFuncWithBody_tree (cfg : Config) (env : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) (r : Cell) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store)
    (hr : s.store.get r = .valtype ⟨Convert.numType (.int t), none⟩) :
    ∃ s', ((elabFuncWithBody cfg [Convert.numType (.int t)] [e.wax] loc none #[r]).run env).run
        s =
      .ok ([e.typed s.store.nodes.size], s') :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWithBody_tree
    cfg env t e he hd loc r s hs hds hr

theorem elabFuncWith_noRot (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc : Loc) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
         (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))]
        [Convert.numType (.int t)] [e.wax] loc none) = .ok ([e.typed 3], st) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWith_noRot
    cfg fenv t e he hd loc

theorem OpTree.shaped_wax (e : OpTree) (he : OpTree.NoRot e) : e.Shaped e.wax :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.OpTree.shaped_wax
    e he

theorem OpTree.typedAt_wax (e : OpTree) (he : OpTree.NoRot e) (c : Nat) :
    e.typedAt e.wax c = e.typed c :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.OpTree.typedAt_wax
    e he c

theorem OpTree.shaped_of_reloc (l : Loc) (e : OpTree) (he : OpTree.NoRot e) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l e.wax) : e.Shaped i :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.OpTree.shaped_of_reloc
    l e he i h

theorem elabAt_shaped (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    ∀ n, e.depth ≤ n → ∀ s, LocalsTyped s t → StoreDesc s.store →
      ∃ st', ((elabAt cfg (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabAt_shaped
    cfg env t ht e i hsh

/-- The former capped form: `hd` is no longer needed (`elabFuncWith_shaped_total`). -/
theorem elabFuncWith_shaped (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (_hd : e.depth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.leaves ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWith_shaped_total
    cfg fenv t e i hsh loc x0 x1 hx0 hx1

/-- From **body** equality up to locations (`relocInstr`); not a parse-level statement. -/
theorem elabFuncWith_of_reloc (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (loc l : Loc) (i : Instr Loc)
    (hi : relocInstr l i = relocInstr l e.wax)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.leaves ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  elabFuncWith_shaped cfg fenv t (OpTree.shaped_of_reloc l e he i hi) hd loc x0 x1 hx0 hx1

theorem elabAt_shaped_total (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (s : State) (hs : LocalsTyped s t) (hd : StoreDesc s.store) :
    ∃ st', ((elabAt cfg n i).run env).run s =
        .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabAt_shaped_total
    cfg env t ht hsh n s hs hd

theorem elabWith_shaped (cfg : Config) (env : ModuleEnv) (t : IValType)
    (ht : t.typ = .i32 ∨ t.typ = .i64) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (s : State) (hs : LocalsTyped s t) (hd : StoreDesc s.store) :
    ∃ st', ((elabWith cfg i).run env).run s =
        .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
      st'.nodes.size = s.store.nodes.size + e.leaves ∧ StoreInv st' s.store.nodes.size t ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabWith_shaped cfg env t ht hsh s hs hd

theorem elabFuncWith_shaped_total (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] [i] loc none) = .ok ([e.typedAt i 3], st) ∧
      st.nodes.size = 3 + e.leaves ∧ StoreInv st 3 ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < 3 →
        st.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabEntry.elabFuncWith_shaped_total
    cfg fenv t e i hsh loc x0 x1 hx0 hx1

theorem elabFuncWith_noRot_total (cfg : Config) (fenv : ModuleEnv) (t : Silmaril.Wasm.IntType)
    (e : OpTree) (he : OpTree.NoRot e) (loc : Loc) :
    ∃ st, Elab.run fenv (elabFuncWith cfg
        [(some (Convert.ident (Convert.localName 0)), Convert.numType (.int t)),
         (some (Convert.ident (Convert.localName 1)), Convert.numType (.int t))]
        [Convert.numType (.int t)] [e.wax] loc none) = .ok ([e.typed 3], st) := by
  obtain ⟨st, h, -⟩ := elabFuncWith_shaped_total cfg fenv t (OpTree.shaped_wax e he) loc
    (Convert.ident (Convert.localName 0)) (Convert.ident (Convert.localName 1)) rfl rfl
  exact ⟨st, OpTree.typedAt_wax e he 3 ▸ h⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
