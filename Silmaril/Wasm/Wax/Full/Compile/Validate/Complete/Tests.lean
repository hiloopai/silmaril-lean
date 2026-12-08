module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Complete.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.Complete.Thms

/-! # A two-function module validated from declarative typings

`twoFn` has one type `(i32) → i32` and two functions of that type:
* `f0`: `local.get 0`;
* `f1`: `local.get 0; if (result i32) (local.get 0; call 0) else (block (result i32)
  (local.get 0))`, a call inside structured control.

`twoFn_ok` obtains `checkModule twoFn true = .ok` from `checkModule_of_bodyT`: the
declarations are decided in the kernel, and each body is given an explicit `BodyT`
derivation. The `#guard`s check the verdicts in the interpreter, and a negative control
(`f1` returning nothing) is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CompleteTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def fnSub : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def body0 : List BInstr := [.localGet 0]

def body1 : List BInstr :=
  [.localGet 0, .if () (some (.valType .i32)) [.localGet 0, .call 0]
    [.block () (some (.valType .i32)) [.localGet 0]]]

def twoFn : Module where
  types := [#[(none, fnSub)]]
  functions := [0, 0]
  exports := [{ name := "run", kind := .func, index := 1 }]
  code := [{ locals := [], body := body0 }, { locals := [], body := body1 }]

/-- The body context of either function. -/
abbrev C₁ : Ctx := { moduleCtx twoFn true with locals := #[.i32], returns := [.i32] }

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem call0 (C : Ctx) (h : plainType? C (.call 0) = some ([.i32], [.i32])) (ι : Init) :
    InstrT C ι (.call 0) [.i32] [.i32] ι := .plain rfl h

theorem get0 (C : Ctx) (hl : C.locals = #[.i32]) (ι : Init) :
    InstrT C ι (.localGet 0) [] [.i32] ι := .localGet (by simp [hl]) (.inl rfl)

theorem typed0 : BodyT C₁ 1 body0 :=
  ⟨_, .intro (.cons (pre := []) (a' := []) (get0 _ rfl _) trivial .nil) ⟨.inl rfl, trivial⟩⟩

/-- The parameter is initialized. -/
abbrev ι₀ : Init := Array.ofFn (n := 1) fun x => decide (x.1 < 1)

theorem typed1 : BodyT C₁ 1 body1 := by
  refine ⟨_, .intro (.cons (pre := []) (a' := []) (get0 _ rfl _) trivial
    (.cons (pre := []) (a' := [.i32])
      (InstrT.if (ι := ι₀) (ps := []) (rs := [.i32]) (ι₁ := ι₀) (ι₂ := ι₀)
        rfl ?_ ?_)
      ⟨.inl rfl, trivial⟩ .nil)) ⟨.inl rfl, trivial⟩⟩
  · exact .intro (.cons (pre := []) (a' := []) (get0 _ rfl _) trivial
      (.cons (pre := []) (a' := [.i32]) (call0 _ (by decide +kernel) _)
        ⟨.inl rfl, trivial⟩ .nil))
      ⟨.inl rfl, trivial⟩
  · exact .intro (.cons (pre := []) (a' := [])
      (InstrT.block (ps := []) (rs := [.i32]) rfl
        (.intro (.cons (pre := []) (a' := []) (get0 _ rfl _) trivial .nil) ⟨.inl rfl, trivial⟩))
      trivial .nil) ⟨.inl rfl, trivial⟩

/-- **Validated from declarative typings.** -/
theorem twoFn_ok : checkModule twoFn true = .ok := by
  refine checkModule_of_bodyT (.inl rfl) (ok_of_toBool (by decide +kernel))
    (ok_of_toBool (by decide +kernel)) (by decide) ?_
  intro p hp
  simp only [twoFn, List.zipIdx, List.zipIdx_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed0⟩
  · exact ⟨[.i32], [.i32], by decide +kernel, rfl, typed1⟩

meta section

#guard checkModule twoFn true == .ok && checkModule twoFn false == .ok

-- Negative control: `f1`'s `if` leaves nothing, so the function returns no value.
#guard checkModule { twoFn with code := [{ locals := [], body := body0 },
  { locals := [], body := [.localGet 0, .if () none [] []] }] } true != .ok

end

end Silmaril.Wasm.Wax.Full.Validate.CompleteTests
