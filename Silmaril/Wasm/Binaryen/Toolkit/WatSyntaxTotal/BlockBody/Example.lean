module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Defs

/-! # Structured `block` and `if` bodies: witnesses

`module` is the module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Block`), one type
`(i32) → i32` and two exported functions:

* `inc`: `(block (result i32) local.get 0 i32.const 1 i32.add)`;
* `pick`: `local.get 0 (if (result i32) (then i32.const 0xFFFFFFFF)
  (else (block (result i32) local.get 0 i32.const 2 i32.mul)))`, a block nested in a branch.

`emptyModule` adds the `.empty` block type, which these Wax bodies do not emit:
`(block (result) local.get 0 local.set 1) local.get 1` with one `i32` local. Kernel theorems give
the round trip through canonical Core WAT with exact `Core` equality; `#guard` pins the rendered
text. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.BlockBodyExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Anonymous local index `n`. -/
abbrev loc (n : Nat) (h : n < 2 ^ 32 := by decide) : LocalIdx := ⟨⟨n, h⟩⟩

def i32T : ValType := .num (.int .i32)

def funcs : List Func :=
  [⟨⟨⟨0, by decide⟩⟩, [],
     [.block (.value i32T) [.localGet (loc 0), .intConst .i32 1, .intBinOp .i32 .add]]⟩,
   ⟨⟨⟨0, by decide⟩⟩, [],
     [.localGet (loc 0), .if_ (.value i32T) [.intConst .i32 0xFFFFFFFF]
       [.block (.value i32T) [.localGet (loc 0), .intConst .i32 2, .intBinOp .i32 .mul]]]⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32T], [i32T])] [] [] [] funcs
    [⟨"inc", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"pick", .func ⟨⟨1, by decide⟩⟩⟩]

theorem i32_block : BlockTypeOK (.value i32T) := .inr ⟨_, .i32, rfl⟩

theorem decl_ok : ∀ d ∈ [([i32T], [i32T])], NumericDeclOK d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;> exact .i32

theorem module_member : BlockFunctionsExports module := by
  refine ⟨_, [], [], [], funcs, _, decl_ok, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨fun t ht => by simp at ht, by simp, fun i hi => ?_, _, _, rfl⟩
      change _ ∈ [_] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      refine .block i32_block fun j hj => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact .leaf (.localGet _)
      · exact .leaf (.num (.intConst _ _))
      · exact .leaf (.num (.intBinOp _ _))
    · refine ⟨fun t ht => by simp at ht, by simp, fun i hi => ?_, _, _, rfl⟩
      change _ ∈ [_, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact .leaf (.localGet _)
      · refine .if_ i32_block (fun j hj => ?_) (fun j hj => ?_)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          subst hj
          exact .leaf (.num (.intConst _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          subst hj
          refine .block i32_block fun k hk => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl
          · exact .leaf (.localGet _)
          · exact .leaf (.num (.intConst _ _))
          · exact .leaf (.num (.intBinOp _ _))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  blockFunctionsExports_canonicalReadback module_member

/-- `(i32) → i32` with one `i32` local and an `.empty` block. -/
def emptyModule : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32T], [i32T])] [] [] []
    [⟨⟨⟨0, by decide⟩⟩, [i32T],
      [.block .empty [.localGet (loc 0), .localSet (loc 1)], .localGet (loc 1)]⟩]
    [⟨"copy", .func ⟨⟨0, by decide⟩⟩⟩]

theorem emptyModule_member : BlockFunctionsExports emptyModule := by
  refine ⟨_, [], [], [], _, _, decl_ok, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    refine ⟨fun t ht => ?_, by simp, fun i hi => ?_, _, _, rfl⟩
    · change _ ∈ [_] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      exact .i32
    · change _ ∈ [_, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · refine .block (.inl rfl) fun j hj => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact .leaf (.localGet _)
        · exact .leaf (.localSet _)
      · exact .leaf (.localGet _)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, trivial⟩

theorem emptyModule_canonicalReadback : canonicalReadback? emptyModule = some emptyModule :=
  blockFunctionsExports_canonicalReadback emptyModule_member

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local) (block (result i32) local.get 0 i32.const 1 i32.add)) " ++
    "(func (type 0) (local) local.get 0 (if (result i32) (then i32.const 4294967295) " ++
    "(else (block (result i32) local.get 0 i32.const 2 i32.mul)))) " ++
    "(export \"inc\" (func 0)) (export \"pick\" (func 1)))")
#guard ((canonicalReadback? module).bind moduleSyntax?) == moduleSyntax? module
#guard (moduleSyntax? emptyModule).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local i32) (block (result) local.get 0 local.set 1) local.get 1) " ++
    "(export \"copy\" (func 0)))")
#guard ((canonicalReadback? emptyModule).bind moduleSyntax?) == moduleSyntax? emptyModule

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.BlockBodyExample
