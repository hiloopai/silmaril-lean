module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Thms

/-! # Direct `return_call`: witness

`module` is the module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.ReturnCall`): one
type `(i32) → i32` and two exported, mutually tail-calling functions:
* `even`: `local.get 0 i32.const 0 i32.le_s if (result i32) i32.const 1 else local.get 0
  i32.const 1 i32.sub return_call 1 end`;
* `odd`: the same with `i32.const 0` and `return_call 0`.

`module_member` places it in `ReturnCallFunctionsExports`, so its round trip through canonical
Core WAT (`module_canonicalReadback`) is an instance of the general
`returnCallFunctionsExports_canonicalReadback`. This is text read-back, not validation: tail-call
type agreement and operand stacks are not checked here.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def i32T : ValType := .num (.int .i32)

/-- `n <=s 0 ? base : return_call callee (n - 1)`, as Wax compiles it. -/
def body (base : BitVec 32) (callee : Nat) (h : callee < 2 ^ 32) : List Instr :=
  [.localGet ⟨⟨0, by decide⟩⟩, .intConst .i32 0, .intRelOp .i32 (.le .signed),
   .if_ (.value i32T) [.intConst .i32 base]
     [.localGet ⟨⟨0, by decide⟩⟩, .intConst .i32 1, .intBinOp .i32 .sub,
      .returnCall ⟨⟨callee, h⟩⟩]]

def even : Func := ⟨⟨⟨0, by decide⟩⟩, [], body 1 1 (by decide)⟩

def odd : Func := ⟨⟨⟨0, by decide⟩⟩, [], body 0 0 (by decide)⟩

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([i32T], [i32T])] [] [] [] [even, odd]
    [⟨"even", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"odd", .func ⟨⟨1, by decide⟩⟩⟩]

theorem decl_ok : ∀ d ∈ [([i32T], [i32T])], NumericDeclOK d := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;> exact .i32

theorem body_instr (base : BitVec 32) (callee : Nat) (h : callee < 2 ^ 32) :
    ∀ i ∈ body base callee h, ReturnCallInstr i := by
  intro i hi
  simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact .select (.numeric (.leaf (.localGet _)))
  · exact .select (.numeric (.leaf (.num (.intConst _ _))))
  · exact .select (.numeric (.intRelOp _ _))
  · refine .if_ (.inr ⟨_, .i32, rfl⟩) (fun j hj => ?_) (fun j hj => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      subst hj
      exact .select (.numeric (.leaf (.num (.intConst _ _))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact .select (.numeric (.leaf (.localGet _)))
      · exact .select (.numeric (.leaf (.num (.intConst _ _))))
      · exact .select (.numeric (.leaf (.num (.intBinOp _ _))))
      · exact .returnCall _

theorem module_member : ReturnCallFunctionsExports module := by
  refine ⟨_, [], [], [], [even, odd], _, decl_ok, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨fun t ht => by simp [even] at ht, by simp [even], body_instr _ _ _, _, _, rfl⟩
    · exact ⟨fun t ht => by simp [odd] at ht, by simp [odd], body_instr _ _ _, _, _, rfl⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- **Round trip through canonical Core WAT**, from the general profile theorem. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  returnCallFunctionsExports_canonicalReadback module_member

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ReturnCallExample
