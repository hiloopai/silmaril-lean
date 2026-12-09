module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompletePoly.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompletePoly.Thms

/-! # `br_table` and tail calls, validated from bottom-typed derivations

`polyMod` has one type `(i32) → i32` and two functions of that type:
* `f0`: `local.get 0; local.get 0; br_table 0`. `br_table` (no targets, default `0`)
  branches to the function's label with the `i32` result. Its derivation is the `brTable`
  rule.
* `f1`: `unreachable; return_call 0`. The tail call takes its argument from the
  polymorphic stack, typed `bot`.

Neither body is in `fragDL`; both are in `fragPL`. `polyMod_ok` obtains the verdict from
`checkModule_ok_iff_bodyP` with explicit `BodyB` derivations. The `#guard`s check the
verdicts and the fragments, and a negative control (`br_table` to a label that does not
exist) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompletePolyTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnSub : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.localGet 0, .localGet 0, .brTable [] 0]

def body1 : List BInstr := [.unreachable, .returnCall 0]

def polyMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx polyMod true with locals := #[.i32], returns := [.i32] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := [.val .i32]) (a := [])
        (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
        (.cons (pre := []) (a := [.val .i32, .val .i32])
          (.brTable (C := C₂) (a' := [.val .i32])
            (fun l hl => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              subst hl
              exact ⟨[.i32], rfl, .inl rfl, trivial⟩)
            (.val .i32) (.inl rfl) [] [.bot]) .nil)))
    ⟨trivial, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot])
      (.cons (pre := []) (a := [.bot])
        (.poly (a' := [.bot]) (.returnCall (C := C₂) (ps := [.i32]) (rs := [.i32])
          (by decide +kernel) (by decide +kernel) [] []) rfl ⟨trivial, trivial⟩ [.bot]) .nil))
    ⟨trivial, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem polyMod_ok : checkModule polyMod true = .ok := by
  refine (checkModule_ok_iff_bodyP (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [polyMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule polyMod true == .ok && checkModule polyMod false == .ok

-- Both bodies are outside `fragDL` and inside `fragPL`.
#guard !fragDL body0 && !fragDL body1 && fragPL body0 && fragPL body1

-- Negative control: `br_table` to label 5, which does not exist.
#guard checkModule { polyMod with code := [{ locals := [], body := body0 },
  { locals := [], body := [.localGet 0, .localGet 0, .brTable [5] 0] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompletePolyTests
