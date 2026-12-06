module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamWrites

@[expose] public section

/-! # Local writes: production reification, stack effects and ordering

These are claims about production validation (`checkSeq`), the typed fold
(`Fold.foldSeq Stack.oracle`) and conversion (`Convert.term`, `Convert.forest`). They make no
claim about semantic equivalence, Wax text or bytes.

* **Context and stack effects.** `initLocals_self`: after a write to an initialized local,
  production's context `C.initLocals [k]` is `C`. `checkInstr_localSet` and
  `checkInstr_localTee` give the exact typed effects: `[t] → []` and `[t] → [t]`, both
  recording `[k]`.
* **Mismatch with `ReifiesP`.** Production records written locals in the result of `checkSeq`,
  so `local.tee` does not satisfy `ReifiesP.check`. `ReifiesW` adds the written locals `ws`
  explicitly (`withWrites`). `reifiesW_of_reifiesP` embeds every existing `ReifiesP` with
  `ws = []`.
* **Primitive reification.** `reifiesS_set`: `code ++ [local.set k]` is a statement
  `pre ++ [setWax k w]` writing `ws ++ [k]`. `reifiesW_tee`: `code ++ [local.tee k]` is a value
  of the same type, `teeWax k w`, with the operand's prefix `pre` in front.
* **Sequencing.** `forest_seq`: statements in sequence, then a final value. The writes are
  recorded in source order, the fold leaves one arity-0 entry per statement then the value, and
  the forest converts to each statement's prefix and statement, in order.
* **Ordering: a structural fold barrier.** A statement's entry has arity 0 and stops
  production's `takeArgs` (`takeArgs_stmt`). A later instruction therefore never takes, as an
  operand, a statement or any entry before it (`fold_bin_after_stmt`, `exOrder`), and those
  entries stay separate forest elements in source order. A write's operand prefix is emitted
  before the statement expression and kept in full (`reifiesS_set`, `reifiesW_tee`). This is
  fold and conversion structure only, not a claim that reads and writes keep their meaning.
  Writes are covered only for locals that are already `⟨.set, num t⟩`. `local.tee` is not
  composed as an operand of other nodes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- **A write to an initialized local leaves production's context unchanged.** -/
theorem initLocals_self (C : Context) (k : Nat) (t : CValType)
    (h : C.locals[k]? = some ⟨.set, t⟩) : C.initLocals [k] = C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.initLocals_self C k t h

/-- **The stack effect of `local.set`**: `[t] → []`, recording `[k]`. -/
theorem checkInstr_localSet (C : Context) (S : List CValType) (x : Silmaril.Wasm.LocalIdx)
    (q : Init) (nt : Silmaril.Wasm.NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localSet x) = some (.normal 1 [x.toNat] []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.checkInstr_localSet C S x q nt h

/-- **The stack effect of `local.tee`**: `[t] → [t]`, recording `[k]`. -/
theorem checkInstr_localTee (C : Context) (S : List CValType) (x : Silmaril.Wasm.LocalIdx)
    (q : Init) (nt : Silmaril.Wasm.NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localTee x) =
      some (.normal 1 [x.toNat] [Ty.num nt]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.checkInstr_localTee C S x q nt h

/-- Every `ReifiesP` operand is a `ReifiesW` operand that writes nothing. -/
theorem reifiesW_of_reifiesP {C : Context} {code : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {x : Fold.Term} {pre : List (Instr Loc)} {w : Instr Loc}
    (h : ReifiesP C code nt x pre w) : ReifiesW C code nt [] x pre w :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_of_reifiesP h

/-- **`local.set` on an initialized numeric local is a statement**: the operand's prefix, then
`setWax k w`, writing the operand's locals and then `k`. -/
theorem reifiesS_set {C : Context} {ca : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (x : Silmaril.Wasm.LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesS C (ca ++ [.localSet x]) (ws ++ [x.toNat])
      (.node (Fold.head (.localSet x)) 0 [xa] []) pa (setWax x.toNat wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesS_set x h ha

/-- **`local.tee` on an initialized numeric local preserves the value**: same type, the
operand's prefix, then `teeWax k w`. -/
theorem reifiesW_tee {C : Context} {ca : List Silmaril.Wasm.Instr} {nt : Silmaril.Wasm.NumType}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Instr Loc)} {wa : Instr Loc}
    (x : Silmaril.Wasm.LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesW C (ca ++ [.localTee x]) nt (ws ++ [x.toNat])
      (.node (Fold.head (.localTee x)) 0 [xa] []) pa (teeWax x.toNat wa) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.reifiesW_tee x h ha

/-- **A later instruction never takes a statement entry as an operand.** -/
theorem takeArgs_stmt (n : Nat) (x : Fold.Term) (stk : List Fold.Entry) :
    Fold.takeArgs n ((x, 0) :: stk) = ([], (x, 0) :: stk) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.takeArgs_stmt n x stk

/-- **Statement sequencing.** Statements `ss` then a final value `e`. -/
theorem forest_seq {C : Context} (ss : List (ReifiedS C)) {ce : List Silmaril.Wasm.Instr}
    {nt : Silmaril.Wasm.NumType} {we : List Nat} {xe : Fold.Term} {pe : List (Instr Loc)}
    {e : Instr Loc} (he : ReifiesW C ce nt we xe pe e) :
    (∀ (S : List CValType) (g : Option (List CValType)) (rest : List Silmaril.Wasm.Instr),
      checkSeq atomC tyOkC C S false g (ss.flatMap (·.code) ++ ce ++ rest) =
        withWrites (ss.flatMap (·.ws) ++ we)
          (checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest)) ∧
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] (ss.flatMap (·.code) ++ ce) =
      (xe, 1) :: (ss.map fun s => (s.term, 0)).reverse ∧
    Fold.forest ((xe, 1) :: (ss.map fun s => (s.term, 0)).reverse) = ss.map (·.term) ++ [xe] ∧
    (∀ (tys : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys d (ss.map (·.term) ++ [xe]) =
        .ok (ss.flatMap (fun s => s.pre ++ [s.wax]) ++ pe ++ [e], [])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.forest_seq ss he

/-- **Ordering through a binary operator**: after an operand, a statement and an operand, an
integer binary operator takes only the last operand and gets one hole. -/
theorem fold_bin_after_stmt (C : Context) (S : List CValType) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntBinOp) (xs xb : Fold.Term) (stk : List Fold.Entry)
    (rest : List Silmaril.Wasm.Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t), Ty.num (.int t)], false⟩
        ((xb, 1) :: (xs, 0) :: stk) (.intBinOp t o :: rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t)], false⟩
        ((.node (Fold.head (.intBinOp t o)) 1 [xb] [], 1) :: (xs, 0) :: stk) rest :=
  Proofs.Wasm.Wax.Full.Decompile.Param.WritesP.fold_bin_after_stmt C S t o xs xb stk rest

/-! ## Kernel-checked mixed write/read example -/

/-- A context with three `i32` locals, all initialized. -/
def exCtxW : Context :=
  { locals := [⟨.set, Ty.num (.int .i32)⟩, ⟨.set, Ty.num (.int .i32)⟩,
      ⟨.set, Ty.num (.int .i32)⟩] }

/-- Local index `k`. -/
def exL (k : Nat) (h : k < 2 ^ 32 := by decide) : Silmaril.Wasm.LocalIdx := ⟨⟨k, h⟩⟩

/-- `x_k` as a Wax expression. -/
def exXk (k : Nat) : Instr Loc := Convert.mk (.get (Convert.ident (Convert.localName k)))

/-- `local.get k` as a fold tree. -/
def exGetT (k : Nat) (h : k < 2 ^ 32 := by decide) : Fold.Term :=
  .node (Fold.head (.localGet (exL k h))) 0 [] []

/-- The statement `x_1 = x_0 + 1`, from `local.get 0; i32.const 1; i32.add; local.set 1`. -/
theorem exSet : ∃ x, ReifiesS exCtxW
    ([.localGet (exL 0)] ++ [.intConst .i32 1] ++ [.intBinOp .i32 .add] ++ [.localSet (exL 1)])
    [1] x [] (setWax 1 (binBody .add (exXk 0) (litWax .i32 1))) :=
  ⟨_, reifiesS_set (exL 1) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_bin .add (reifies_local exCtxW 0 (by decide) (.int .i32) rfl)
      (reifies_int exCtxW .i32 1))))⟩

/-- The value `tee x_2 = x_1 + x_0`, whose code has `local.get 1` after `exSet`'s `local.set 1`. -/
theorem exTee : ∃ x, ReifiesW exCtxW
    ([.localGet (exL 1)] ++ [.localGet (exL 0)] ++ [.intBinOp .i32 .add] ++ [.localTee (exL 2)])
    (.int .i32) [2] x [] (teeWax 2 (binBody .add (exXk 1) (exXk 0))) :=
  ⟨_, reifiesW_tee (exL 2) rfl (reifiesW_of_reifiesP (reifiesP_of_reifies
    (reifies_bin .add (reifies_local exCtxW 1 (by decide) (.int .i32) rfl)
      (reifies_local exCtxW 0 (by decide) (.int .i32) rfl))))⟩

/-- The mixed body: `local.set 1`, then a value containing `local.get 1` that ends in
`local.tee 2`. -/
def exBody : List Silmaril.Wasm.Instr :=
  [.localGet (exL 0), .intConst .i32 1, .intBinOp .i32 .add, .localSet (exL 1),
    .localGet (exL 1), .localGet (exL 0), .intBinOp .i32 .add, .localTee (exL 2)]

/-- **Kernel-checked: a mixed write/read body.** Production validation of `exBody` against
result `i32` succeeds and records the writes `[1, 2]` in source order. The body's forest
converts to the statement `x_1 = x_0 + 1` followed by `tee x_2 = x_1 + x_0`, in that order. -/
theorem exMixed :
    checkSeq atomC tyOkC exCtxW [] false (some [Ty.num (.int .i32)]) exBody =
      some ([Ty.num (.int .i32)], [1, 2], 0) ∧
    ∃ ts : List Fold.Term,
      Fold.forest (Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ [] exBody) = ts ∧
      ∀ tys d, Convert.forest tys d ts =
        .ok ([setWax 1 (binBody .add (exXk 0) (litWax .i32 1)),
          teeWax 2 (binBody .add (exXk 1) (exXk 0))], []) := by
  obtain ⟨xs, hs⟩ := exSet
  obtain ⟨xe, he⟩ := exTee
  obtain ⟨hc, hf, hfo, hcv⟩ := forest_seq [⟨_, _, xs, _, _, hs⟩] he
  refine ⟨?_, _, rfl, fun tys d => ?_⟩
  · have h : checkSeq atomC tyOkC exCtxW [] false (some [Ty.num (.int .i32)]) exBody = _ :=
      hc [] (some [Ty.num (.int .i32)]) []
    rw [h]
    with_unfolding_all rfl
  · have h : Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ [] exBody = _ := hf
    rw [h, hfo, hcv]
    rfl

/-- **Kernel-checked: a write stops operand folding.** In
`local.get 0; i32.const 5; local.set 0; local.get 0; i32.add`, the `add` takes only the
`local.get` after the `local.set`. The `local.get` before it stays first in the forest, the
`local.set` stays second, and the `add` keeps one hole. -/
theorem exOrder :
    Fold.forest (Fold.foldSeq Stack.oracle ⟨exCtxW, [], false⟩ []
      [.localGet (exL 0), .intConst .i32 5, .localSet (exL 0), .localGet (exL 0),
        .intBinOp .i32 .add]) =
      [exGetT 0,
        .node (Fold.head (.localSet (exL 0))) 0 [.node (Fold.head (.intConst .i32 5)) 0 [] []] [],
        .node (Fold.head (.intBinOp .i32 .add)) 1 [exGetT 0] []] := by
  have h0 : ∀ S stk rest, Fold.foldSeq Stack.oracle ⟨exCtxW, S, false⟩ stk
      ([.localGet (exL 0)] ++ rest) = Fold.foldSeq Stack.oracle
        ⟨exCtxW, S ++ [Ty.num (.int .i32)], false⟩ ((exGetT 0, 1) :: stk) rest :=
    (reifies_local exCtxW 0 (by decide) (.int .i32) rfl).fold
  have hs := (reifiesS_set (exL 0) rfl
    (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies_int exCtxW .i32 5)))).fold
  rw [show [Silmaril.Wasm.Instr.localGet (exL 0), .intConst .i32 5, .localSet (exL 0),
      .localGet (exL 0), .intBinOp .i32 .add] =
      [.localGet (exL 0)] ++ (([.intConst .i32 5] ++ [.localSet (exL 0)]) ++
        ([.localGet (exL 0)] ++ [.intBinOp .i32 .add])) from rfl,
    h0, hs, h0,
    show ([] : List CValType) ++ [Ty.num (.int .i32)] ++ [Ty.num (.int .i32)] =
      [] ++ [Ty.num (.int .i32), Ty.num (.int .i32)] from rfl,
    fold_bin_after_stmt exCtxW [] .i32 .add]
  rfl

/-- **Kernel-checked: the ordered forest converts in order.** The forest of `exOrder` converts to
`x_0`, then `x_0 = 5`, then `_ + x_0`. The earlier `x_0` stays a separate statement ahead of
the `x_0 = 5` statement, and the `add` keeps a hole for it. -/
theorem exOrderConv (tys : List Silmaril.Wasm.SubType) (d : Nat) :
    Convert.forest tys d
      [exGetT 0,
        .node (Fold.head (.localSet (exL 0))) 0 [.node (Fold.head (.intConst .i32 5)) 0 [] []] [],
        .node (Fold.head (.intBinOp .i32 .add)) 1 [exGetT 0] []] =
      .ok ([exXk 0, setWax 0 (litWax .i32 5), binBody .add Convert.hole (exXk 0)], []) := by
  with_unfolding_all rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
