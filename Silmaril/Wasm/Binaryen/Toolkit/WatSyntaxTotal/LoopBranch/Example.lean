module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Defs

/-! # `loop`, branches and comparisons: witness

`module` is the module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Loop`), one type
`(i32) → i32`:

* `count`, one `i32` local: `i32.const 0 local.set 1 (loop (result) local.get 1 local.get 0
  i32.lt_s (if (result) (then local.get 1 i32.const 1 i32.add local.set 1 br 1) (else)))
  local.get 1`. Wax's `br $l` targets the loop, depth 1 under the `if`;
* `brk`: `(block (result i32) local.get 0 (if (result) (then i32.const 7 br 1) (else))
  i32.const 9)`. Wax's `br $l` targets the block, depth 1 under the `if`.

A kernel theorem gives the round trip through canonical Core WAT with exact `Core` equality, with
no branch-scope premise. Separately, both bodies are `BranchesInScope`, counting the function's
implicit label (`count_inScope`, `brk_inScope`). `br 0` at the top of a body is in scope (the
function label) and `br 1` is not (`top_br0_inScope`, `top_br1_not_inScope`). The
canonical-parser boundary is pinned: `br_table 0 0` is built (`#guard`) but rejected by the
canonical sequence parser (`brTable_not_parsed`). -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.LoopBranchExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Anonymous local index `n`. -/
abbrev loc (n : Nat) (h : n < 2 ^ 32 := by decide) : LocalIdx := ⟨⟨n, h⟩⟩

/-- Relative label depth `n`. -/
abbrev lbl (n : Nat) (h : n < 2 ^ 32 := by decide) : LabelIdx := ⟨⟨n, h⟩⟩

def i32T : ValType := .num (.int .i32)

def count : Func :=
  ⟨⟨⟨0, by decide⟩⟩, [i32T],
    [.intConst .i32 0, .localSet (loc 1),
     .loop .empty [.localGet (loc 1), .localGet (loc 0), .intRelOp .i32 (.lt .signed),
       .if_ .empty [.localGet (loc 1), .intConst .i32 1, .intBinOp .i32 .add, .localSet (loc 1),
         .br (lbl 1)] []],
     .localGet (loc 1)]⟩

def brk : Func :=
  ⟨⟨⟨0, by decide⟩⟩, [],
    [.block (.value i32T) [.localGet (loc 0), .if_ .empty [.intConst .i32 7, .br (lbl 1)] [],
      .intConst .i32 9]]⟩

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32T], [i32T])] [] [] [] [count, brk]
    [⟨"count", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"brk", .func ⟨⟨1, by decide⟩⟩⟩]

theorem decl_ok : ∀ d ∈ [([i32T], [i32T])], NumericDeclOK d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;> exact .i32

theorem count_loop : ∀ i ∈ count.body, LoopInstr i := by
  intro i hi
  change _ ∈ [_, _, _, _] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact .leaf (.num (.intConst _ _))
  · exact .leaf (.localSet _)
  · refine .loop (.inl rfl) fun j hj => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact .leaf (.localGet _)
    · exact .leaf (.localGet _)
    · exact .intRelOp _ _
    · refine .if_ (.inl rfl) (fun k hk => ?_) (fun k hk => by simp at hk)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact .leaf (.localGet _)
      · exact .leaf (.num (.intConst _ _))
      · exact .leaf (.num (.intBinOp _ _))
      · exact .leaf (.localSet _)
      · exact .br _
  · exact .leaf (.localGet _)

theorem brk_loop : ∀ i ∈ brk.body, LoopInstr i := by
  intro i hi
  change _ ∈ [_] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  refine .block (.inr ⟨_, .i32, rfl⟩) fun j hj => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact .leaf (.localGet _)
  · refine .if_ (.inl rfl) (fun k hk => ?_) (fun k hk => by simp at hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .leaf (.num (.intConst _ _))
    · exact .br _
  · exact .leaf (.num (.intConst _ _))

theorem module_member : LoopFunctionsExports module := by
  refine ⟨_, [], [], [], [count, brk], _, decl_ok, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨fun t ht => ?_, by simp [count], count_loop, _, _, rfl⟩
      change _ ∈ [_] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact .i32
    · exact ⟨fun t ht => by simp [brk] at ht, by simp [brk], brk_loop, _, _, rfl⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text; no branch-scope premise. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  loopFunctionsExports_canonicalReadback module_member

/-! ## Branch scope, separately -/

theorem count_inScope : BranchesInScope count := by
  intro i hi
  change _ ∈ [_, _, _, _] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact .leaf (.num (.intConst _ _))
  · exact .leaf (.localSet _)
  · refine .loop fun j hj => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact .leaf (.localGet _)
    · exact .leaf (.localGet _)
    · exact .intRelOp _ _
    · refine .if_ (fun k hk => ?_) (fun k hk => by simp at hk)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact .leaf (.localGet _)
      · exact .leaf (.num (.intConst _ _))
      · exact .leaf (.num (.intBinOp _ _))
      · exact .leaf (.localSet _)
      · exact .br (by decide)
  · exact .leaf (.localGet _)

theorem brk_inScope : BranchesInScope brk := by
  intro i hi
  change _ ∈ [_] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  refine .block fun j hj => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact .leaf (.localGet _)
  · refine .if_ (fun k hk => ?_) (fun k hk => by simp at hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .leaf (.num (.intConst _ _))
    · exact .br (by decide)
  · exact .leaf (.num (.intConst _ _))

/-- At the top of a body, `br 0` targets the implicit function label. -/
theorem top_br0_inScope : InScope 1 (.br (lbl 0)) := .br (by decide)

/-- At the top of a body, `br 1` has no target. -/
theorem top_br1_not_inScope : ¬ InScope 1 (.br (lbl 1)) := by
  intro h
  cases h with
  | br h => exact absurd h (by decide)
  | leaf h => cases h with
    | num h => cases h

/-! ## Canonical-parser boundary: `br_table`

The builder emits `br_table` (executable pin below); the canonical sequence parser has no case
for it (kernel theorem). `parseSupported?` would fall back to `Source.module?`, which these proofs
do not use. -/

theorem brTable_not_parsed :
    (parseInstructions? [Text.K "br_table", Text.K "0", Text.K "0"]).isNone = true := by
  decide +kernel

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local i32) i32.const 0 local.set 1 (loop (result) local.get 1 " ++
    "local.get 0 i32.lt_s (if (result) (then local.get 1 i32.const 1 i32.add local.set 1 " ++
    "br 1) (else))) local.get 1) " ++
    "(func (type 0) (local) (block (result i32) local.get 0 (if (result) (then i32.const 7 " ++
    "br 1) (else)) i32.const 9)) " ++
    "(export \"count\" (func 0)) (export \"brk\" (func 1)))")
#guard ((canonicalReadback? module).bind moduleSyntax?) == moduleSyntax? module
#guard instructionSyntax? (.brTable [lbl 0] (lbl 0)) ==
  some [Text.K "br_table", Text.K "0", Text.K "0"]

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.LoopBranchExample
