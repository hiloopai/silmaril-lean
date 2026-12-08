module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteCast.Thms

/-! # Branching casts, from bottom-typed derivations

`castMod` has one type `(anyref) → anyref` and three functions of that type:
* `f0`: `local.get 0; br_on_cast 0 anyref eqref`. The fall-through is `(ref any)`, which
  matches the result `anyref`.
* `f1`: `local.get 0; br_on_cast_fail 0 anyref (ref eq)`. The label receives `anyref`; the
  fall-through is `(ref eq)`.
* `f2`: `unreachable; br_on_cast 0 anyref eqref`: the cast in dead code, on a `bot` operand.

None of the bodies is in `fragVL`; all are in `fragKL`. `castMod_ok` obtains the verdict
from `checkModule_ok_iff_bodyKL` with explicit `BodyB` derivations. The descriptor casts
(`*_desc_eq`) are covered by the proof but have no concrete test here (they need types with
descriptors). The `#guard`s check the verdicts and the fragments, and a negative control (a
cast whose annotated source the operand does not match) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteCastTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def anyRef : BValType := .ref ⟨true, .any⟩

def fnSub : BSubType where
  typ := .func { params := #[(none, anyRef)], results := #[anyRef] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.localGet 0, .brOnCast 0 ⟨true, .any⟩ ⟨true, .eq⟩]

def body1 : List BInstr := [.localGet 0, .brOnCastFail 0 ⟨true, .any⟩ ⟨false, .eq⟩]

def body2 : List BInstr := [.unreachable, .brOnCast 0 ⟨true, .any⟩ ⟨true, .eq⟩]

def castMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 },
    { locals := [], body := body2 }]

abbrev C₁ : Ctx := { moduleCtx castMod true with locals := #[anyRef], returns := [anyRef] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [anyRef]) (.localGet (t := anyRef) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val anyRef])
        (.lift (.brOnCast (C := C₂) (L := []) (t := anyRef) rfl (by decide +kernel)
          (by decide +kernel)) ⟨.inl rfl, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [anyRef]) (.localGet (t := anyRef) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val anyRef])
        (.lift (.brOnCastFail (C := C₂) (L := []) (t := anyRef) rfl (by decide +kernel)
          (by decide +kernel)) ⟨.inl rfl, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

theorem typed2 : BodyB C₁ 1 body2 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot])
      (.cons (pre := []) (a := [.bot])
        (.lift (.brOnCast (C := C₂) (L := []) (t := anyRef) rfl (by decide +kernel)
          (by decide +kernel)) ⟨trivial, trivial⟩ rfl) .nil))
    ⟨.inr (by decide +kernel), trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem castMod_ok : checkModule castMod true = .ok := by
  refine (checkModule_ok_iff_bodyKL (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [castMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨[anyRef], [anyRef], by decide +kernel, rfl, typed0⟩
  · exact ⟨[anyRef], [anyRef], by decide +kernel, rfl, typed1⟩
  · exact ⟨[anyRef], [anyRef], by decide +kernel, rfl, typed2⟩

meta section

#guard checkModule castMod true == .ok && checkModule castMod false == .ok

-- The bodies are outside `fragVL` and inside `fragKL`.
#guard !fragVL body0 && !fragVL body1 && !fragVL body2 &&
  fragKL body0 && fragKL body1 && fragKL body2

-- Negative control: the cast source `i31ref` does not take the `anyref` operand.
#guard checkModule { castMod with code := [{ locals := [], body := body0 },
  { locals := [], body := body1 },
  { locals := [], body := [.localGet 0, .brOnCast 0 ⟨true, .i31⟩ ⟨true, .i31⟩] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteCastTests
