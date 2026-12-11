module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.Defs
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Thms
import Silmaril.Wasm.Verify.Kernel.Defs
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.Range.Basic
import all Init.Data.List.Sort.Basic

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples

open Silmaril Silmaril.Wasm.Text Silmaril.Wasm.Text.Core Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Wax.Full PlainReadback PlainReadback.TypeOrder PlainReadback.TypeOrder.Examples

theorem simple_resolves (e f : Option String) :
    (Resolve.module_ {} (simpleTarget e f)).toOption.map (·.payload) =
      some (payload (simpleFields e f)) := by kernel_rfl

theorem nested_resolves (e f x : Option String) :
    (Resolve.module_ {} (nestedTarget e f x)).toOption.map (·.payload) =
      some (payload (nestedFields e f)) := by cases x <;> kernel_rfl

private def tag := L [K "tag", .atom (.id "e"), L [K "param", K "i32"]]

private def xs := [tag, L [K "func", .atom (.id "f")]]

private def ys := [tag, L [K "func", .atom (.id "f"), L [K "param", .atom (.id "x"), K "i32"],
  L [K "result", K "i32", K "i32"], K "block", L [K "result", K "i32", K "i32"],
  K "unreachable", K "end"]]

private def fs := simpleFields (some "e") (some "f")
private def gs := nestedFields (some "e") (some "f")

private theorem simple_fields : Fields (doc xs) xs (outputs fs) (outputs fs) := by
  have walk : Pass (context (outputs fs)) xs (outputs fs) :=
    .cons (by kernel_rfl) (.cons (by kernel_rfl) .nil)
  exact ⟨rfl, walk, walk, rfl, by decide +kernel, rfl, by decide +kernel⟩

private theorem nested_fields : Fields (doc ys) ys (outputs gs) (outputs gs) := by
  have walk : Pass (context (outputs gs)) ys (outputs gs) :=
    .cons (by kernel_rfl) (.cons (by kernel_rfl) .nil)
  exact ⟨rfl, walk, walk, rfl, by decide +kernel, rfl, by decide +kernel⟩

private theorem simple_domain : Domain fs := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro t ht
    simp [fs, simpleFields, Field.uses] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro fn hf
    simp [functions, fs, simpleFields] at hf
    subst fn; rfl

private theorem nested_domain : Domain gs := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro t ht
    simp [gs, nestedFields, Field.uses] at ht
    rcases ht with rfl | rfl | rfl <;> rfl
  · intro fn hf
    simp [functions, gs, nestedFields] at hf
    subst fn
    simp only [List.map_cons, List.map_nil, Rename.instr, Rename.block]
    kernel_rfl

private def simpleWat := "(tag $e (param i32))\n(func $f)\n"

private def nestedWat := r#"(tag $e (param i32))
(func $f (param $x i32) (result i32 i32)
  block (result i32 i32)
    unreachable
  end
)
"#

theorem simple_readback : Regression simple (simpleFields (some "e") (some "f")) := by
  refine ⟨by kernel_rfl, by kernel_rfl, by decide +kernel, ?_⟩

  refine TypeOrder.compileWat (opts := {}) (src := simple) (fs := fs)
    (p := (frontEnd {} simple).toOption.getD [])
    (t := simpleTarget (some "e") (some "f"))
    (s := simpleWat) (x := doc xs) (xs := xs) (first := outputs fs)
    ?_ ?_ ?_ (simple_resolves (some "e") (some "f")) ?_ ?_ simple_fields simple_domain
  all_goals kernel_rfl

theorem nested_readback : Regression nested (nestedFields (some "e") (some "f")) := by
  refine ⟨by kernel_rfl, by kernel_rfl, by decide +kernel, ?_⟩

  refine TypeOrder.compileWat (opts := {}) (src := nested) (fs := gs)
    (p := (frontEnd {} nested).toOption.getD [])
    (t := nestedTarget (some "e") (some "f") (some "x"))
    (s := nestedWat) (x := doc ys) (xs := ys) (first := outputs gs)
    ?_ ?_ ?_ (nested_resolves (some "e") (some "f") (some "x"))
    ?_ ?_ nested_fields nested_domain
  all_goals kernel_rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples
