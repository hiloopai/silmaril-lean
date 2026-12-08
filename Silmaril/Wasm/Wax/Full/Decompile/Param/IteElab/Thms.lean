module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeElab.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteElab

@[expose] public section

/-! # Production elaboration of one unlabelled result-valued `if` over `BTree` subtrees

This is I2 of the result-valued `if` work: the production elaboration of
`if c { a } else { b }`, with no label, no parameters, one declared integer result
`T = Convert.numType (.int t)` and an explicit `else`. Each branch is a single statement. It uses
the production configuration `configWith fr cd`. It does **not** define the shared I0 model. Its
statements are about instructions, so a later model can instantiate them.

**The seam** (`elabLane_ite`) holds for any `t`, given the condition's elaboration to one cell
holding `i32` and the two branch `seqWith` runs. Production order:
1. the condition is synthesized, then checked against `i32` (Wasm `if` consumes `i32`);
2. the fresh result cell `cr` is made;
3. the label `⟨none, some #[cr], [], false⟩` is pushed;
4. the then-branch and the else-branch run with trailing type `T`;
5. the label is popped, the locals restored, and each branch end checked against `cr`.

The typed node is `.if_ none ⟨[], [T]⟩ c' ⟨[a'], tl⟩ (some ⟨[b'], el⟩)`, annotated `#[cr]`.
* `elabAt_ite`: synthesis position, the dispatcher at `n + 1`. The control lane is first.
* `elabCheckedAt_ite`: check position, the check dispatcher at `n + 2`. **One level more than a
  block**: no check mode handles a declared-result `if` (`checked_decline_ite`), so production
  runs `elabAt` at `n + 1`, then checks the result cell against `T`. A function body or a
  block or branch statement is in check position (`classifyTrailing`).

**The `BTree` instance** (`elab_ite_bTree`). Its starting domain is **`i32` only**. A `BTree`'s
leaves are the `T`-typed parameters and it has no comparison, so a `BTree` condition has type
`i32` only when `t = .i32`; production rejects an `i64` one. The premises:
* `BTree.Shaped .i32` for condition, then-branch and else-branch;
* `max c.depth (max a.depth b.depth) + 1 ≤ n`;
* the entry-state premises of `elab_bTree`.

Its conclusions:
* `elabAt (n + 1)` and `elabCheckedAt (n + 2)` both return the typed node, where
  `c0 = s.store.nodes.size` and `cr = c0 + c.cells`;
  * the condition is numbered from `c0`;
  * the then-branch from `cr + 1`;
  * the else-branch from `cr + 1 + a.cells`;
* there are `c.cells + 1 + a.cells + b.cells` new cells, all `i32` (`StoreInv`);
* only the store and `seqUninit` change.

**Not here.** The shared I0 model and its `elabFuncWith` packaging (later, against the agreed
model), `i64`, the parser, lowering and validation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The `if` seam.** Production `Control.elabLane` on `if ic { ia } else { ib }` (no label,
no parameters, the one declared integer result `T`, synthesis position), given the condition's
elaboration and the two branch `seqWith` runs. -/
theorem elabLane_ite (cfg : Config) (ei : Instr Loc → ElabM TypedInstr)
    (ec : IValType → Instr Loc → ElabM TypedInstr) (t : Silmaril.Wasm.IntType)
    (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 s3 : State) (c' a' b' : TypedInstr) (vc va vb : Cell) (L' : LabelInfo)
    (hc : ((ei ic).run env).run s = .ok (c', s1)) (hcc : c'.info.cells = #[vc])
    (hvc : s1.store.get vc = .valtype i32)
    (hA : ((seqWith ei [ia] (some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s1 with store := (s1.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                  labels := ⟨none, some #[s1.store.nodes.size], [], false⟩ :: s1.labels } =
      .ok (([a'], #[va], true), s2))
    (hB : ((seqWith ei [ib] (some (⟨Convert.numType (.int t), none⟩, ec))).run env).run
        { s2 with reachable := true } = .ok (([b'], #[vb], true), s3))
    (hlab : s3.labels = L' :: s1.labels)
    (hva : s3.store.get va = .valtype ⟨Convert.numType (.int t), none⟩)
    (hvb : s3.store.get vb = .valtype ⟨Convert.numType (.int t), none⟩)
    (hcr : s3.store.get s1.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((Control.elabLane (hooksOf cfg ei ec)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s =
      .ok (some (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ c' ⟨[a'], tl⟩
            (some ⟨[b'], el⟩)) (annot #[s1.store.nodes.size] info) hints),
        { s3 with labels := s1.labels, locals := s1.locals, reachable := true }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.elabLane_ite cfg ei ec t ic ia ib tl el info hints env
    s s1 s2 s3 c' a' b' vc va vb L' hc hcc hvc hA hB hlab hva hvb hcr

/-- **Synthesis position**, production dispatcher at `n + 1`: the control lane's `.if_` arm. -/
theorem elabAt_ite (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 s3 : State) (c' a' b' : TypedInstr) (vc va vb : Cell)
    (L' : LabelInfo)
    (hc : ((elabAt (configWith fr cd) n ic).run env).run s = .ok (c', s1))
    (hcc : c'.info.cells = #[vc]) (hvc : s1.store.get vc = .valtype i32)
    (hA : ((seqWith (elabAt (configWith fr cd) n) [ia]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s1 with store := (s1.store.make (.valtype ⟨Convert.numType (.int t), none⟩)).2,
                  labels := ⟨none, some #[s1.store.nodes.size], [], false⟩ :: s1.labels } =
      .ok (([a'], #[va], true), s2))
    (hB : ((seqWith (elabAt (configWith fr cd) n) [ib]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) n))).run env).run
        { s2 with reachable := true } = .ok (([b'], #[vb], true), s3))
    (hlab : s3.labels = L' :: s1.labels)
    (hva : s3.store.get va = .valtype ⟨Convert.numType (.int t), none⟩)
    (hvb : s3.store.get vb = .valtype ⟨Convert.numType (.int t), none⟩)
    (hcr : s3.store.get s1.store.nodes.size = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabAt (configWith fr cd) (n + 1)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s =
      .ok (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ c' ⟨[a'], tl⟩ (some ⟨[b'], el⟩))
          (annot #[s1.store.nodes.size] info) hints,
        { s3 with labels := s1.labels, locals := s1.locals, reachable := true }) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.elabAt_ite fr cd n t ic ia ib tl el info hints env s
    s1 s2 s3 c' a' b' vc va vb L' hc hcc hvc hA hB hlab hva hvb hcr

/-- No check mode of the production configuration handles a declared-result `if`. -/
theorem checked_decline_ite (fr : List (String × String × Bool)) (cd : Bool) (h : Hooks)
    (e : IValType) (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc)
    (hints : Hints) (env : ModuleEnv) (s : State) :
    ∀ ck ∈ (configWith fr cd).checked,
      ((ck h e (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩
        (some ⟨[ib], el⟩)) info hints)).run env).run s = .ok (none, s) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.checked_decline_ite fr cd h e t ic ia ib tl el info
    hints env s

/-- **Check position**, production check dispatcher at `n + 2`: every check mode declines, so the
`if` is elaborated by `elabAt` at `n + 1`, then its result cell is checked against `T`. -/
theorem elabCheckedAt_ite (fr : List (String × String × Bool)) (cd : Bool) (n : Nat)
    (t : Silmaril.Wasm.IntType) (ic ia ib : Instr Loc) (tl el info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s' : State) (r : TypedInstr)
    (hr : ((elabAt (configWith fr cd) (n + 1)
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s = .ok (r, s'))
    (cr : Cell) (hcells : r.info.cells = #[cr])
    (hcr : s'.store.get cr = .valtype ⟨Convert.numType (.int t), none⟩) :
    ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int t), none⟩
        (.mk (.if_ none ⟨[], [Convert.numType (.int t)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩)) info
          hints)).run env).run s = .ok (r, s') :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.elabCheckedAt_ite fr cd n t ic ia ib tl el info hints
    env s s' r hr cr hcells hcr

/-- A branch body `[i]` for a shaped tree, at dispatcher fuel `m + 1` with trailing type `T`: a
block is checked, anything else synthesized (`elab_bTree`). -/
theorem seqWith_bTreeAt (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    (t : Silmaril.Wasm.IntType) {e : BTree} {i : Instr Loc} (hsh : BTree.Shaped t e i) (m : Nat)
    (hd : e.depth ≤ m) (X : State)
    (hs : LocalsTyped X ⟨Convert.numType (.int t), none⟩) (hds : StoreDesc X.store) :
    ∃ st', ((seqWith (elabAt (configWith fr cd) (m + 1)) [i]
        (some (⟨Convert.numType (.int t), none⟩, elabCheckedAt (configWith fr cd) (m + 1)))).run
          env).run X =
        .ok (([e.typedAt i X.store.nodes.size], #[e.cell X.store.nodes.size], true),
          { X with store := st', reachable := true, blockArgs := #[], seqUninit := X.uninit }) ∧
      st'.nodes.size = X.store.nodes.size + e.cells ∧
      StoreInv st' X.store.nodes.size ⟨Convert.numType (.int t), none⟩ ∧
      ∀ j, j < X.store.nodes.size → st'.nodes[j]? = X.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.seqWith_bTreeAt fr cd env t hsh m hd X hs hds

/-- **The instance**: `if c { a } else { b }` over shaped rotation-free `.i32` trees. -/
theorem elab_ite_bTree (fr : List (String × String × Bool)) (cd : Bool) (env : ModuleEnv)
    {c a b : BTree} {ic ia ib : Instr Loc} (hc : BTree.Shaped .i32 c ic)
    (ha : BTree.Shaped .i32 a ia) (hb : BTree.Shaped .i32 b ib) (tl el info : Loc)
    (hints : Hints) (n : Nat) (hd : max c.depth (max a.depth b.depth) + 1 ≤ n) (s : State)
    (hs : LocalsTyped s ⟨Convert.numType (.int .i32), none⟩) (hds : StoreDesc s.store)
    (hr : s.reachable = true) (hba : s.blockArgs = #[]) :
    ∃ st',
      ((elabAt (configWith fr cd) (n + 1)
          (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
            info hints)).run env).run s =
        .ok (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
              (c.typedAt ic s.store.nodes.size)
              ⟨[a.typedAt ia (s.store.nodes.size + c.cells + 1)], tl⟩
              (some ⟨[b.typedAt ib (s.store.nodes.size + c.cells + 1 + a.cells)], el⟩))
            (annot #[s.store.nodes.size + c.cells] info) hints,
          { s with store := st', seqUninit := s.uninit }) ∧
      ((elabCheckedAt (configWith fr cd) (n + 2) ⟨Convert.numType (.int .i32), none⟩
          (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩ ic ⟨[ia], tl⟩ (some ⟨[ib], el⟩))
            info hints)).run env).run s =
        .ok (.mk (.if_ none ⟨[], [Convert.numType (.int .i32)]⟩
              (c.typedAt ic s.store.nodes.size)
              ⟨[a.typedAt ia (s.store.nodes.size + c.cells + 1)], tl⟩
              (some ⟨[b.typedAt ib (s.store.nodes.size + c.cells + 1 + a.cells)], el⟩))
            (annot #[s.store.nodes.size + c.cells] info) hints,
          { s with store := st', seqUninit := s.uninit }) ∧
      st'.nodes.size = s.store.nodes.size + (c.cells + 1 + a.cells + b.cells) ∧
      StoreInv st' s.store.nodes.size ⟨Convert.numType (.int .i32), none⟩ ∧
      ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  Proofs.Wasm.Wax.Full.Decompile.ParamIteElab.elab_ite_bTree fr cd env hc ha hb tl el info hints n
    hd s hs hds hr hba

end Silmaril.Wasm.Wax.Full.Decompile.Param
