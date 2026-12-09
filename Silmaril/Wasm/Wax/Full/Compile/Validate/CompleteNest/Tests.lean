module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteNest.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteNest.Thms

/-! # Terminators nested in blocks, validated from bottom-typed derivations

`nestMod` has one type `(i32) → i32` and two functions of that type:
* `f0`: `block { local.get 0; return }; local.get 0`. The block's body ends in `return`;
  the block still yields its (empty) results, and the code after it is reachable.
* `f1`: `local.get 0; block { unreachable }`.

Neither body is in `fragF2T` (the terminator is inside a block); both are in `fragNT`.
`nestMod_ok` obtains the verdict from `checkModule_ok_iff_bodyN` with explicit `BodyB`
derivations. The `#guard`s check the verdicts, and a negative control (a nested `br` to a
label that does not exist) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteNestTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnSub : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.block () none [.localGet 0, .return], .localGet 0]

def body1 : List BInstr := [.localGet 0, .block () none [.unreachable]]

def nestMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx nestMod true with locals := #[.i32], returns := [.i32] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

/-- Inside the block. -/
abbrev C₃ : Ctx := C₂.withLabel []

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.block (ps := []) (rs := []) rfl trivial
        (.intro (.cons (pre := []) (a := [])
            (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
            (.cons (pre := []) (a := [.val .i32])
              (.poly (a' := [.val .i32]) (.return (C := C₃) [] []) rfl ⟨.inl rfl, trivial⟩
                []) .nil))
          trivial))
      (.cons (pre := []) (a := [])
        (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl) .nil))
    ⟨.inl rfl, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := [.val .i32]) (a := [])
        (.block (ps := []) (rs := []) rfl trivial
          (.intro (.cons (pre := []) (a := [])
              (.poly (a' := []) (.unreachable (C := C₃) [] []) rfl trivial []) .nil)
            trivial)) .nil))
    ⟨.inl rfl, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem nestMod_ok : checkModule nestMod true = .ok := by
  refine (checkModule_ok_iff_bodyN (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [nestMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule nestMod true == .ok && checkModule nestMod false == .ok

-- Both bodies are outside `fragF2T` and inside `fragNT`.
#guard !fragF2T body0 && !fragF2T body1 && fragNT body0 && fragNT body1

-- Negative control: the nested `br 2` names a label that does not exist.
#guard checkModule { nestMod with code := [{ locals := [], body := body0 },
  { locals := [], body := [.localGet 0, .block () none [.br 2]] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteNestTests
