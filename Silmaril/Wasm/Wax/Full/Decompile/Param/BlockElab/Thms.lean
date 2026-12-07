module

public import Silmaril.Wasm.Wax.Full.Elab.Registry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab

@[expose] public section

/-! # Production elaboration of a value-typed block `do T { j; }`

`BTree` (`EBlock.Defs`) puts value-typed blocks `do T { e; }` in operand position. These
statements are about the production elaborator on such a block: `Control.elabBlock`, reached
through the dispatcher `elabAt` (synthesis position) and `elabCheckedAt` (check position) of
`configWith fr cd`, with its exact fuel. `T` is `⟨Convert.numType (.int t), none⟩`.

**The seam.** `elabBlock_value` is parametric in the body. It needs only the body's `seqWith` run
on the state after `elabBlock` pushes the result cell `c = s.store.nodes.size` and the label. The
run must leave a single value `v`, at a reachable end, with the label stack as it found it. At the
end `v` and `c` must both hold `T`. The block then returns its body and `#[c]`, and only the label
stack and `reachable` change. This covers any `expected`. The trailing type is `T`, or `none` when
`expected` is set and `j` is a nested block, which synthesizes (`trailingResult`).
* `elabAt_block`: the dispatcher at `n + 1`. The control lane is registered first; its `.block`
  arm is `elabBlock` with `expected = none`. The body runs with the dispatcher at `n`.
* `elabCheckedAt_block`: the check dispatcher at `n + 1`. `Control.checked` is the first check
  mode. It runs `elabBlock` with `expected = some T`, then `checkWith` of `c` against `T`.

**Operand position.** A block in operand position is in synthesis position. `elabAt_block`
returns one cell holding `T`. That is exactly the premise shape of the dispatcher's `binOp` lemmas
(`elabAt_binOp_num`, `elabAt_binOp_int`). `elabAt_binOp_block_shaped` is the composed instance.

**Representatives.** Each is on a shaped rotation-free operator tree `i` (`OpTree.Shaped`) of depth
at most `n`, from a state whose parameters are typed `T` (`LocalsTyped`) and whose store links point
down (`StoreDesc`):
* `elabAt_block_shaped`: `do T { i; }` in synthesis position, at fuel `n + 2`;
* `elabCheckedAt_block_shaped`: the same block in check position, at fuel `n + 2`;
* `elabAt_block_nested_shaped`: `do T { do T { i; } }`, at fuel `n + 3`. The inner block is the
  outer body's trailing statement, so `seqWith` checks it (`seqWith_single_checked`);
* `elabAt_binOp_block_shaped`: `a ⊕ do T { i; }` for `⊕ ∈ {+, -, *}` and any left operand `a`
  that elaborates to one `T` cell, at fuel `n + 3`.

**Scope.** No label, no parameters and exactly one declared result, which is an integer type. The
body has exactly one statement. Fuel, typing and store premises are explicit. The full `BTree`
induction and the lowering driver are not covered here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- One `seqWith` step on a single statement in check position: the trailing type is
`some (T, ck)`, the statement qualifies (`classifyTrailing`), and the stack before it is empty and
reachable, so `seqWith` runs `ck T j`. -/
theorem seqWith_single_checked (recur : Instr Loc → ElabM TypedInstr) (j : Instr Loc)
    (T : IValType) (ck : IValType → Instr Loc → ElabM TypedInstr)
    (env : ModuleEnv) (s s' : State) (j' : TypedInstr) (c : Cell)
    (hh : (holeEvents j).filter (·.1) = []) (hargs : statementArgs 0 j.desc = 0)
    (htr : classifyTrailing j.desc = true) (hpoly : stackPolymorphic j.desc = false)
    (hinl : inlineStatement j.desc = false)
    (hj : ((ck T j).run env).run { s with reachable := true, holes := [], blockArgs := #[] } =
      .ok (j', s'))
    (hcells : j'.info.cells = #[c]) (hholes : s'.holes = []) (hba : s'.blockArgs = #[]) :
    ((seqWith recur [j] (some (T, ck))).run env).run s =
      .ok (([j'], #[c], true),
        { s' with holes := s.holes, blockArgs := #[], locals := s.locals, seqUninit := s'.uninit,
                  uninit := s.uninit ++ s'.uninit.filter (· ∉ s.uninit) }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.seqWith_single_checked recur j T ck env s s' j' c
    hh hargs htr hpoly hinl hj hcells hholes hba

/-- **The block seam**: production `Control.elabBlock` on `do T { j; }` for any `expected`,
given the body's `seqWith` run. -/
theorem elabBlock_value (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (t : Silmaril.Wasm.IntType) (j : Instr Loc)
    (expected : Option IValType) (env : ModuleEnv) (s s2 : State) (j' : TypedInstr) (v : Cell)
    (L' : LabelInfo)
    (hseq : ((seqWith ei [j] ((if expected.isSome && Control.nestedBlock j.desc then none
        else some (⟨Convert.numType (.int t), none⟩ : IValType)).map (·, ec))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((Control.elabBlock (hooksOf cfg ei ec) none ⟨[], [Convert.numType (.int t)]⟩ false [j]
        expected).run env).run s =
      .ok (([j'], #[s.store.nodes.size]), { s2 with labels := s.labels, reachable := true }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabBlock_value cfg ei ec t j expected env s s2
    j' v L' hseq hcells hlab hv hc

/-- **Synthesis position**, production dispatcher at `n + 1`: the control lane's `.block` arm. -/
theorem elabAt_block (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith (elabAt (configWith fr cd) n) [j]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabAt (configWith fr cd) (n + 1)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabAt_block fr cd n t j body hbody info hints env
    s s2 j' v L' hseq hcells hlab hv hc

/-- **Check position**, production check dispatcher at `n + 1`: `Control.checked`, then
`checkWith` of the result cell. A nested-block body synthesizes (`trailingResult`). -/
theorem elabCheckedAt_block (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (j : Instr Loc) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [j]) (info : Loc) (hints : Hints) (env : ModuleEnv) (s s2 : State)
    (j' : TypedInstr) (v : Cell) (L' : LabelInfo)
    (hseq : ((seqWith (elabAt (configWith fr cd) n) [j]
        (if Control.nestedBlock j.desc then none
          else some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run
          env).run
        { s with store := (s.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                 labels := ⟨none, some #[s.store.nodes.size], [], false⟩ :: s.labels } =
      .ok (([j'], #[v], true), s2))
    (hcells : j'.info.cells = #[v]) (hlab : s2.labels = L' :: s.labels)
    (hv : s2.store.get v = .valtype ⟨Convert.numType (.int t), none⟩)
    (hc : s2.store.get s.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedAt (configWith fr cd) (n + 1) ⟨Convert.numType (.int t), none⟩
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ⟨[j'], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s2 with labels := s.labels, reachable := true }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabCheckedAt_block fr cd n t j body hbody info
    hints env s s2 j' v L' hseq hcells hlab hv hc

/-- **Representative, synthesis position**: `do T { i; }` for a shaped tree `i`, at `n + 2`. -/
theorem elabAt_block_shaped (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) (n : Nat)
    (hd : e.depth ≤ n) (body : Located (List (Instr Loc))) (hbody : body.desc = [i])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 2)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s.store.nodes.size + 1)], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabAt_block_shaped fr cd env t hsh n hd body hbody
    info hints s hs hds

/-- **Representative, check position**: the same block checked against `T`, at `n + 2`. -/
theorem elabCheckedAt_block_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (body : Located (List (Instr Loc))) (hbody : body.desc = [i])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s.store.nodes.size + 1)], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabCheckedAt_block_shaped fr cd env t hsh n hd
    body hbody info hints s hs hds

/-- **Representative, nested**: `do T { do T { i; } }`, at `n + 3`. -/
theorem elabAt_block_nested_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (ibody : Located (List (Instr Loc))) (hibody : ibody.desc = [i])
    (iinfo : Loc) (ihints : Hints) (body : Located (List (Instr Loc)))
    (hbody : body.desc = [.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ ibody) iinfo ihints])
    (info : Loc) (hints : Hints) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3)
        (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) info hints)).run env).run s =
      .ok (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
                ⟨[e.typedAt i (s.store.nodes.size + 2)], ibody.loc⟩)
              (annot #[s.store.nodes.size + 1] iinfo) ihints], body.loc⟩)
          (annot #[s.store.nodes.size] info) hints,
        { s with store := st', reachable := true, blockArgs := #[], seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + 2 + e.leaves ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabAt_block_nested_shaped fr cd env t hsh n hd
    ibody hibody iinfo ihints body hbody info hints s hs hds

/-- **Representative, operand**: `a ⊕ do T { i; }` for `⊕ ∈ {+, -, *}`, at `n + 3`. -/
theorem elabAt_binOp_block_shaped (fr : List (String × String × Bool)) (cd : Bool)
    (env : ModuleEnv) (t : Silmaril.Wasm.IntType) {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (n : Nat) (hd : e.depth ≤ n) (op : Located BinOp)
    (hop : op.desc = .add ∨ op.desc = .sub ∨ op.desc = .mul) (a : Instr Loc)
    (body : Located (List (Instr Loc))) (hbody : body.desc = [i]) (binfo info : Loc)
    (bhints hints : Hints) (s s1 : State) (a' : TypedInstr) (ca : Cell)
    (ha : ((elabAt (configWith fr cd) (n + 2) a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca])
    (hta : s1.store.get ca = .valtype ⟨Convert.numType (.int t), none⟩)
    (hs : LocalsTyped s1 ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc s1.store) :
    ∃ st', ((elabAt (configWith fr cd) (n + 3)
        (.mk (.binOp op a (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ body) binfo bhints))
          info hints)).run env).run s =
      .ok (.mk (.binOp op a' (.mk (.block none ⟨[], [Convert.numType (.int t)]⟩
            ⟨[e.typedAt i (s1.store.nodes.size + 1)], body.loc⟩)
            (annot #[s1.store.nodes.size] binfo) bhints)) (annot #[ca] info) hints,
        { s1 with store := st', reachable := true, blockArgs := #[], seqUninit := s1.uninit }) ∧
      st'.nodes.size = s1.store.nodes.size + 1 + e.leaves ∧
      StoreInv st' s1.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < s1.store.nodes.size → st'.nodes[j]? = s1.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamBlockElab.elabAt_binOp_block_shaped fr cd env t hsh n hd op
    hop a body hbody binfo info bhints hints s s1 a' ca ha hca hta hs hds

end Silmaril.Wasm.Wax.Full.Decompile.Param
