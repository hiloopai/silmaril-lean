module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteDead.Thms

/-! # Dead code after terminators, validated from bottom-typed derivations

`deadMod` has one type `(i32) → i32` and two functions of that type:
* `f0`: `unreachable; select; ref.is_null`. The derivation types `select`'s operands and
  result as `bot`, and `bot` matches `ref.is_null`'s reference operand. This is
  `botSelectSeq`, which `SeqT` (no bottom types) does not type (`Link.Thms`, in the empty
  context).
* `f1`: `local.get 0; return; drop; local.get 0`. After `return`, `drop` pops a `bot`
  operand from the polymorphic stack.

Neither body is in `fragNT` (code follows a terminator); both are in `fragDL`. `deadMod_ok`
obtains the verdict from `checkModule_ok_iff_bodyD` with explicit `BodyB` derivations. The
`#guard`s check the verdicts and the fragments, and a negative control (dead code reading a
local that does not exist) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteDeadTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnSub : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.unreachable, .select none, .refIsNull]

def body1 : List BInstr := [.localGet 0, .return, .drop, .localGet 0]

def deadMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx deadMod true with locals := #[.i32], returns := [.i32] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot, .bot, .bot])
      (.cons (pre := []) (a := [.bot, .bot, .bot])
        (.selectBot .bot .bot .bot rfl rfl trivial (.inl rfl))
        (.cons (pre := []) (a := [.bot])
          (.lift (b := [.i32]) (.refIsNull ⟨true, .any⟩) ⟨trivial, trivial⟩ rfl) .nil)))
    ⟨.inl rfl, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val .i32])
        (.poly (a' := [.val .i32]) (.return (C := C₂) [] []) rfl ⟨.inl rfl, trivial⟩ [.bot])
        (.cons (pre := []) (a := [.bot])
          (.lift (b := []) (.drop .i32) ⟨trivial, trivial⟩ rfl)
          (.cons (pre := []) (a := [])
            (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl) .nil))))
    ⟨.inl rfl, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem deadMod_ok : checkModule deadMod true = .ok := by
  refine (checkModule_ok_iff_bodyD (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [deadMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule deadMod true == .ok && checkModule deadMod false == .ok

-- Both bodies are outside `fragNT` and inside `fragDL`.
#guard !fragNT body0 && !fragNT body1 && fragDL body0 && fragDL body1

-- Negative control: dead code still has to be valid; local 5 does not exist.
#guard checkModule { deadMod with code := [{ locals := [], body := body0 },
  { locals := [], body := [.unreachable, .localGet 5, .drop, .localGet 0] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteDeadTests
