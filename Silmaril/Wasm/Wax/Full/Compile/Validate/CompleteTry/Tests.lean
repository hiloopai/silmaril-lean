module

import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTry.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTry.Thms

/-! # Legacy `try`, from bottom-typed derivations

`tryMod` has the types `(i32) → i32` (type 0) and `(i32) → ()` (type 1, the tag `0`), and
two functions of type 0:
* `f0`: `try (result i32) local.get 0 catch 0 catch_all local.get 0 end`. The `catch`
  handler is empty: the tag's `i32` is the result.
* `f1`: `try (result i32) unreachable end`: dead code in the `try` body.

Both bodies use legacy `try`, which `fragC` now descends into, so both are in `fragGL`. `tryMod_ok` obtains the verdict from `checkModule_ok_iff_bodyB_noHint` with
explicit `BodyB` derivations. The `#guard`s check the verdict and the fragments, and a
negative control (a `catch` of a tag whose parameter is not the result) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteTryTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnS (ps rs : Array BValType) : BSubType where
  typ := .func { params := ps.map (fun t => (none, t)), results := rs }
  supertype := none
  final := true
  descriptor := none
  describes := none

def fnT (ps rs : Array BValType) : BRecType := #[(none, fnS ps rs)]

def body0 : List BInstr :=
  [.try () (some (.valType .i32)) [.localGet 0] [(0, [])] (some [.localGet 0])]

def body1 : List BInstr := [.try () (some (.valType .i32)) [.unreachable] [] none]

def tryMod : Module where
  types := [fnT #[.i32] #[.i32], fnT #[.i32] #[]]
  functions := [0, 0]
  tags := [1]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

abbrev C₁ : Ctx := { moduleCtx tryMod true with locals := #[.i32], returns := [.i32] }

/-- The body context, with the results as the outermost label. -/
abbrev C₂ : Ctx := { C₁ with labels := [C₁.returns] }

theorem typed0 : BodyB C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.try (C := C₂) (ps := []) (rs := [.i32]) rfl trivial
        (.intro (.cons (pre := []) (a := [])
          (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl) .nil)
          ⟨.inl rfl, trivial⟩)
        (.cons (ps := [.i32]) (by decide +kernel) (.intro .nil ⟨.inl rfl, trivial⟩) .nil)
        (.some (.intro (.cons (pre := []) (a := [])
          (.lift (b := [.i32]) (.localGet (t := .i32) rfl (.inl rfl)) trivial rfl) .nil)
          ⟨.inl rfl, trivial⟩)))
      .nil)
    ⟨.inl rfl, trivial⟩⟩

theorem typed1 : BodyB C₁ 1 body1 :=
  ⟨_, .intro (.cons (pre := []) (a := [])
      (.try (C := C₂) (ps := []) (rs := [.i32]) rfl trivial
        (.intro (.cons (pre := []) (a := [])
          (.poly (a' := []) (.unreachable (C := C₂.withLabel [.i32]) [] []) rfl trivial [.bot])
          .nil) ⟨trivial, trivial⟩)
        .nil .none)
      .nil)
    ⟨.inl rfl, trivial⟩⟩

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

/-- **Validated from bottom-typed derivations.** -/
theorem tryMod_ok : checkModule tryMod true = .ok := by
  refine (checkModule_ok_iff_bodyB_noHint (by decide)).mpr ⟨.inl rfl,
    ok_of_toBool (by decide +kernel), ok_of_toBool (by decide +kernel), ?_⟩
  intro p hp
  simp only [tryMod, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule tryMod true == .ok && checkModule tryMod false == .ok

-- Before legacy `try` was in the closure these bodies were outside every `fragC` fragment;
-- now they are in `fragGL`, which equals `fragF3`.
#guard fragGL body0 && fragGL body1 && fragF3L body0 && fragF3L body1

-- Negative control: the tag `0` now carries an `f32`, which is not the result `i32`.
#guard checkModule { tryMod with types := [fnT #[.i32] #[.i32], fnT #[.f32] #[]] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteTryTests
