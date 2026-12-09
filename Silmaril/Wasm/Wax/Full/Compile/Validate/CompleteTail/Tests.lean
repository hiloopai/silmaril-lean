module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Thms

/-! # Bodies ending in a terminator, validated from bottom-typed derivations

`termMod` has one type `(i32) → i32` and two functions of that type:
* `f0`: `local.get 0; return`. After `return` the stack is polymorphic; its derivation
  types the final operand as `bot`, which matches the result `i32`.
* `f1`: `unreachable`.

Neither body is in `fragF2`; both are in `fragF2T`. `termMod_ok` obtains the verdict from
`checkModule_ok_iff_bodyB` with explicit `BodyB` derivations. The `#guard`s check the
verdicts, and a negative control (a `br` to a label that does not exist) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteTailTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnSub : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.localGet 0, .return]

def body1 : List BInstr := [.unreachable]

def termMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx termMod true with locals := #[.i32], returns := [.i32] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val .i32])
        (.poly (a' := [.val .i32]) (.return (C := C₂) [] []) rfl ⟨.inl rfl, trivial⟩
          [.bot]) .nil))
    ⟨trivial, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot]) .nil)
    ⟨trivial, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem termMod_ok : checkModule termMod true = .ok := by
  refine (checkModule_ok_iff_bodyB (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [termMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule termMod true == .ok && checkModule termMod false == .ok

-- Negative control: `br 1` names a label that does not exist.
#guard checkModule { termMod with code := [{ locals := [], body := body0 },
  { locals := [], body := [.localGet 0, .br 1] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteTailTests
