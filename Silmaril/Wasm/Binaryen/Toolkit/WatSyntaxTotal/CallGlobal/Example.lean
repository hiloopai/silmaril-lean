module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Defs

/-! # `return`, `call` and global access: witness

`module` is the module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Call`): type
`(i32) → i32`, a mutable `i32` global initialised to `0`, and two exported functions:

* `bump`: `global.get 0 local.get 0 i32.add global.set 0 global.get 0 return`;
* `twice`: `local.get 0 call 0 call 0`.

A kernel theorem gives the round trip through canonical Core WAT with exact `Core` equality, with
no scope premise. Separately, both bodies are `BodyInScope 2 1 1` (two functions, one global, one
parameter and no locals). -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.CallGlobalExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32T : ValType := .num (.int .i32)

def bump : Func :=
  ⟨⟨⟨0, by decide⟩⟩, [],
    [.globalGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨0, by decide⟩⟩, .intBinOp .i32 .add,
     .globalSet ⟨⟨0, by decide⟩⟩, .globalGet ⟨⟨0, by decide⟩⟩, .return_]⟩

def twice : Func :=
  ⟨⟨⟨0, by decide⟩⟩, [], [.localGet ⟨⟨0, by decide⟩⟩, .call ⟨⟨0, by decide⟩⟩,
    .call ⟨⟨0, by decide⟩⟩]⟩

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32T], [i32T])] [] []
    [⟨⟨.var, i32T⟩, [.intConst .i32 0]⟩] [bump, twice]
    [⟨"bump", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"twice", .func ⟨⟨1, by decide⟩⟩⟩]

theorem decl_ok : ∀ d ∈ [([i32T], [i32T])], NumericDeclOK d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;> exact .i32

theorem module_member : CallFunctionsExports module := by
  refine ⟨_, [], [], _, [bump, twice], _, decl_ok, by simp, by simp, ?_, ?_, ?_, rfl⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact .inl ⟨rfl, _, rfl⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨fun t ht => by simp [bump] at ht, by simp [bump], fun i hi => ?_, _, _, rfl⟩
      change _ ∈ [_, _, _, _, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .globalGet _
      · exact .leaf (.localGet _)
      · exact .leaf (.num (.intBinOp _ _))
      · exact .globalSet _
      · exact .globalGet _
      · exact .return_
    · refine ⟨fun t ht => by simp [twice] at ht, by simp [twice], fun i hi => ?_, _, _, rfl⟩
      change _ ∈ [_, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact .leaf (.localGet _)
      · exact .call _
      · exact .call _
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text; no scope premise. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  callFunctionsExports_canonicalReadback module_member

/-! ## Index scope, separately -/

theorem bump_inScope : BodyInScope 2 1 1 bump.body := by
  intro i hi
  change _ ∈ [_, _, _, _, _, _] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .globalGet (by decide)
  · exact .localGet (by decide)
  · exact .num (.intBinOp _ _)
  · exact .globalSet (by decide)
  · exact .globalGet (by decide)
  · exact .return_

theorem twice_inScope : BodyInScope 2 1 1 twice.body := by
  intro i hi
  change _ ∈ [_, _, _] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact .localGet (by decide)
  · exact .call (by decide)
  · exact .call (by decide)

/-- With a single function, `call 1` would be out of scope. -/
theorem call1_out_of_scope : ¬ ScopeOK 1 1 1 1 (.call ⟨⟨1, by decide⟩⟩) :=
  not_scopeOK_call (by decide)

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i32))) (global (mut i32) i32.const 0) " ++
    "(func (type 0) (local) global.get 0 local.get 0 i32.add global.set 0 global.get 0 " ++
    "return) (func (type 0) (local) local.get 0 call 0 call 0) " ++
    "(export \"bump\" (func 0)) (export \"twice\" (func 1)))")
#guard ((canonicalReadback? module).bind moduleSyntax?) == moduleSyntax? module

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.CallGlobalExample
