module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteConv.Thms

/-! # Conversions and a reachable `br_on_null`, from bottom-typed derivations

`convMod` has one type `(externref) → anyref` and three functions of that type:
* `f0`: `local.get 0; any.convert_extern`, by the `InstrT` rule (nullability kept).
* `f1`: `unreachable; extern.convert_any; any.convert_extern`. The first conversion takes a
  `bot` operand (`externConvertAnyBot`, a non-null result); the second uses its `InstrT`
  rule, and its non-null `any` result matches `anyref` by subtyping.
* `f2`: `local.get 0; any.convert_extern; local.get 0; br_on_null 0; drop`: a reachable
  `br_on_null` by its `InstrT` rule (`CompleteBrNull`'s typed path).

None of the bodies is in `fragBL`; all are in `fragVL`. `convMod_ok` obtains the verdict
from `checkModule_ok_iff_bodyVL` with explicit `BodyB` derivations. The `#guard`s check the
verdicts and the fragments, and a negative control (`any.convert_extern` of an `anyref`) is
rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteConvTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def anyRef : BValType := .ref ⟨true, .any⟩

def externRef : BValType := .ref ⟨true, .extern⟩

def fnSub : BSubType where
  typ := .func { params := #[(none, externRef)], results := #[anyRef] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.localGet 0, .anyConvertExtern]

def body1 : List BInstr := [.unreachable, .externConvertAny, .anyConvertExtern]

def body2 : List BInstr := [.localGet 0, .anyConvertExtern, .localGet 0, .brOnNull 0, .drop]

def convMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 },
    { locals := [], body := body2 }]

abbrev C₁ : Ctx := { moduleCtx convMod true with locals := #[externRef], returns := [anyRef] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [externRef]) (.localGet (t := externRef) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val externRef])
        (.lift (b := [anyRef]) (.anyConvertExtern ⟨true, .extern⟩ (by decide +kernel))
          ⟨.inl rfl, trivial⟩ rfl) .nil))
    ⟨.inl rfl, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot])
      (.cons (pre := []) (a := [.bot])
        (.externConvertAnyBot .bot (.inl rfl))
        (.cons (pre := []) (a := [.val (.ref ⟨false, .extern⟩)])
          (.lift (b := [.ref ⟨false, .any⟩]) (.anyConvertExtern ⟨false, .extern⟩
            (by decide +kernel)) ⟨.inl rfl, trivial⟩ rfl) .nil)))
    ⟨.inr (by decide +kernel), trivial⟩⟩

theorem typed2 : BodyB C₁ 1 body2 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.lift (b := [externRef]) (.localGet (t := externRef) rfl (.inl rfl)) trivial rfl)
      (.cons (pre := []) (a := [.val externRef])
        (.lift (b := [anyRef]) (.anyConvertExtern ⟨true, .extern⟩ (by decide +kernel))
          ⟨.inl rfl, trivial⟩ rfl)
        (.cons (pre := [.val anyRef]) (a := [])
          (.lift (b := [externRef]) (.localGet (t := externRef) rfl (.inl rfl)) trivial rfl)
          (.cons (pre := []) (a := [.val anyRef, .val externRef])
            (.lift (b := [anyRef, .ref ⟨false, .extern⟩])
              (.brOnNull (L := [anyRef]) rfl ⟨true, .extern⟩) ⟨.inl rfl, .inl rfl, trivial⟩ rfl)
            (.cons (pre := [.val anyRef]) (a := [.val (.ref ⟨false, .extern⟩)])
              (.lift (b := []) (.drop (.ref ⟨false, .extern⟩)) ⟨.inl rfl, trivial⟩ rfl)
              .nil)))))
    ⟨.inl rfl, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem convMod_ok : checkModule convMod true = .ok := by
  refine (checkModule_ok_iff_bodyVL (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [convMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨[externRef], [anyRef], by decide +kernel, rfl, typed0⟩
  · exact ⟨[externRef], [anyRef], by decide +kernel, rfl, typed1⟩
  · exact ⟨[externRef], [anyRef], by decide +kernel, rfl, typed2⟩

meta section

#guard checkModule convMod true == .ok && checkModule convMod false == .ok

-- The bodies are outside `fragBL` and inside `fragVL`.
#guard !fragBL body0 && !fragBL body1 && !fragBL body2 &&
  fragVL body0 && fragVL body1 && fragVL body2

-- Negative control: `any.convert_extern` of an `anyref` (not an extern reference).
#guard checkModule { convMod with code := [{ locals := [], body := body0 },
  { locals := [], body := body1 },
  { locals := [], body := [.localGet 0, .anyConvertExtern, .anyConvertExtern] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteConvTests
