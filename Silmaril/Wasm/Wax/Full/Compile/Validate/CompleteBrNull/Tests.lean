module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteBrNull.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteBrNull.Thms

/-! # `br_on_null` and `br_on_non_null` on bottom operands, from bottom-typed derivations

`nullMod` has one type `() → anyref` and two functions of that type:
* `f0`: `unreachable; br_on_null 0; drop`. `br_on_null` on a `bot` operand produces the
  bottom reference type (`brOnNullBot`), which `drop` removes.
* `f1`: `unreachable; br_on_non_null 0; unreachable`. `br_on_non_null` on a `bot` operand
  branches with the label's last (reference) type (`brOnNonNullBot`).

Neither body is in `fragPL`; both are in `fragBL`. `nullMod_ok` obtains the verdict from
`checkModule_ok_iff_bodyBL` with explicit `BodyB` derivations. The `#guard`s check the
verdicts and the fragments, and a negative control (a branch to a label that does not
exist) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteBrNullTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def anyRef : BValType := .ref ⟨true, .any⟩

def fnSub : BSubType where
  typ := .func { params := #[], results := #[anyRef] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.unreachable, .brOnNull 0, .drop]

def body1 : List BInstr := [.unreachable, .brOnNonNull 0, .unreachable]

def nullMod : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx nullMod true with locals := #[], returns := [anyRef] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem typed0 : BodyB C₁ 0 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot, .bot])
      (.cons (pre := []) (a := [.bot, .bot])
        (.brOnNullBot (C := C₂) (l := 0) (L := [anyRef]) (a' := [.bot]) rfl ⟨trivial, trivial⟩
          .bot (.inl rfl))
        (.cons (pre := [.val anyRef]) (a := [.botRef])
          (.lift (b := []) (.drop anyRef) ⟨⟨_, rfl⟩, trivial⟩ rfl) .nil)))
    ⟨.inl rfl, trivial⟩⟩

theorem typed1 : BodyB C₁ 0 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot])
      (.cons (pre := []) (a := [.bot])
        (.brOnNonNullBot (C := C₂) (l := 0) (L := []) (t := anyRef) (a' := []) rfl ⟨_, rfl⟩
          trivial .bot (.inl rfl))
        (.cons (pre := []) (a := [])
          (.poly (a' := []) (.unreachable (C := C₂) [] []) rfl trivial [.bot]) .nil)))
    ⟨trivial, trivial⟩⟩

/-- **Validated from bottom-typed derivations.** -/
theorem nullMod_ok : checkModule nullMod true = .ok := by
  refine (checkModule_ok_iff_bodyBL (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [nullMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[], [anyRef], by decide +kernel, rfl, typed0⟩
  · exact ⟨[], [anyRef], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule nullMod true == .ok && checkModule nullMod false == .ok

-- Both bodies are outside `fragPL` and inside `fragBL`.
#guard !fragPL body0 && !fragPL body1 && fragBL body0 && fragBL body1

-- Negative control: `br_on_non_null 5` names a label that does not exist.
#guard checkModule { nullMod with code := [{ locals := [], body := body0 },
  { locals := [], body := [.unreachable, .brOnNonNull 5, .unreachable] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteBrNullTests
