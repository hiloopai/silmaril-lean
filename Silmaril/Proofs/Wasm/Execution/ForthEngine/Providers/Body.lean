module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
public import Silmaril.Wasm.Execution.Core.Properties

/-! Realization of the partial-arithmetic specification by the Wasm bodies. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {mi : ModuleInst} {x y z : BitVec 32}

private theorem get {i : LocalIdx} (hx : f.local? i = some (some (.i32 x)))
    (vs : List Val) (rest : List Admin) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.localGet i)] ++ rest⟩
      ⟨s, f, vals vs ++ [constI32 x] ++ rest⟩ :=
  (Step.variable (.localGet hx)).steps.ctxtInstrs

private theorem assert_steps (sx : Signedness) (x : BitVec 32) :
    let f := Frame.forCall mi [.i32 x] []
    Steps P host ⟨s, f, expression (Word.assert.body sx)⟩
      ⟨s, f, (if x = 0 then Result.trap else .values []).toAdmin⟩ := by
  let f := Frame.forCall mi [.i32 x] []
  have head : Steps P host ⟨s, f, expression (Word.assert.body sx)⟩
      ⟨s, f, [constI32 x, .plain (.if_ .empty [] [.unreachable])]⟩ :=
    get (i := ⟨0⟩) rfl [] _
  have block (body : Expr) : Step P host ⟨s, f, [.plain (.block .empty body)]⟩
      ⟨s, f, [.label 0 [] (expression body)]⟩ :=
    .block (vs := []) (t₁ := []) (t₂ := []) rfl rfl
  by_cases hx : x = 0
  · subst x
    exact ((((head.tail .ifFalse).tail (block _)).tail (.ctxtLabel (.parametric .unreachable))).tail .trapLabel)
  · rw [ite_eq_right hx]
    exact ((head.tail (.ifTrue hx)).tail (block _)).tail (.labelVals (vs := []))

private theorem numerics (sx : Signedness) (x y : BitVec 32) :
    match divide sx x y with
    | none => ∃ e, intBinOp .i32 (.div sx) x y = .error e
    | some (r, q) => intBinOp .i32 (.rem sx) x y = .ok r ∧ intBinOp .i32 (.div sx) x y = .ok q := by
  by_cases hz : y = 0
  · subst y
    refine ⟨.divideByZero, intBinOp_div_zero .i32 sx x⟩
  rw [divide.eq_def, ite_eq_right hz]
  cases sx
  · dsimp only
    by_cases hov : x = BitVec.intMin 32 ∧ y = -1
    · rw [ite_eq_left hov]
      exact ⟨.overflow, (ite_eq_right hz).trans (ite_eq_left hov)⟩
    · rw [ite_eq_right hov]
      exact ⟨ite_eq_right hz, (ite_eq_right hz).trans (ite_eq_right hov)⟩
  · exact ⟨ite_eq_right hz, ite_eq_right hz⟩

private abbrev binFrame (mi : ModuleInst) (x y : BitVec 32) : Frame :=
  Frame.forCall mi [.i32 x, .i32 y] []

private theorem operands (op : IntBinOp) :
    Steps P host ⟨s, binFrame mi x y, expression (binary op)⟩
      ⟨s, binFrame mi x y, [constI32 x, constI32 y, .plain (.intBinOp .i32 op)]⟩ :=
  (get (x := x) (i := ⟨0⟩) rfl [] _).trans (get (x := y) (i := ⟨1⟩) rfl [.i32 x] _)

private theorem bin_ok {op : IntBinOp} (h : intBinOp .i32 op x y = .ok z) :
    Steps P host ⟨s, binFrame mi x y, expression (binary op)⟩
      ⟨s, binFrame mi x y, [constI32 z]⟩ :=
  (operands op).tail (.numeric (.intBinOp h))

private theorem bin_trap {op : IntBinOp} {e : IntTrap} (h : intBinOp .i32 op x y = .error e) :
    Steps P host ⟨s, binFrame mi x y, expression (binary op)⟩
      ⟨s, binFrame mi x y, [.trap]⟩ :=
  (operands op).tail (.numeric (.intBinOpTrap h))

private theorem quot_steps (sx : Signedness) (x y : BitVec 32) :
    Steps P host ⟨s, binFrame mi x y, expression (Word.quot.body sx)⟩
      ⟨s, binFrame mi x y, (match divide sx x y with
        | none => Result.trap
        | some (_, q) => .values [.i32 q]).toAdmin⟩ := by
  have h := numerics sx x y
  cases hd : divide sx x y <;> rw [hd] at h
  case some => exact bin_ok h.2
  case none =>
    obtain ⟨e, he⟩ := h
    exact bin_trap he

private theorem divmod_steps (sx : Signedness) (x y : BitVec 32) :
    Steps P host ⟨s, binFrame mi x y, expression (Word.divmod.body sx)⟩
      ⟨s, binFrame mi x y, (match divide sx x y with
        | none => Result.trap
        | some (r, q) => .values [.i32 r, .i32 q]).toAdmin⟩ := by
  have h := numerics sx x y
  let tail := expression (binary (.div sx))
  cases hd : divide sx x y <;> rw [hd] at h
  case some p =>
    exact ((bin_ok h.1).ctxtInstrs (vs := []) (rest := tail)).trans
      ((bin_ok h.2).ctxtInstrs (vs := [.i32 p.1]) (rest := []))
  case none =>
    obtain ⟨e, he⟩ := h
    cases hr : intBinOp .i32 (.rem sx) x y with
    | error _ =>
      exact ((bin_trap hr).ctxtInstrs (vs := []) (rest := tail)).tail
        (.trapInstrs (vs := []) (rest := tail) (.inr (by simp [tail, binary, expression])))
    | ok z =>
      exact (((bin_ok hr).ctxtInstrs (vs := []) (rest := tail)).trans
        ((bin_trap he).ctxtInstrs (vs := [.i32 z]) (rest := []))).tail
        (.trapInstrs (vs := [.i32 z]) (rest := []) (.inl (by simp)))

variable {sx : Signedness} {w : Word} {xs : List (BitVec 32)} {r : Result}

theorem accepts (sx : Signedness) (w : Word) (xs : List (BitVec 32)) :
    (∃ r, w.spec? sx xs = some r) ↔ xs.length = w.signature.inputs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases w <;>
    simp [Word.spec?, Word.signature, Word.descriptor]

theorem result_shape (h : w.spec? sx xs = some r) :
    r = .trap ∨ ∃ ys : List (BitVec 32), r = .values (ys.map Val.i32) ∧ ys.length = w.signature.outputs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases w <;>
    simp only [Word.spec?, reduceCtorEq, Option.some.injEq] at h <;> subst r
  · exact .inr ⟨[maximum sx], rfl, rfl⟩
  · split
    · exact .inl rfl
    · exact .inr ⟨[], rfl, rfl⟩
  · cases divide sx x y with
    | none => exact .inl rfl
    | some p => exact .inr ⟨[p.1, p.2], rfl, rfl⟩
  · cases divide sx x y with
    | none => exact .inl rfl
    | some p => exact .inr ⟨[p.2], rfl, rfl⟩

theorem body_steps (h : w.spec? sx xs = some r) :
    let f := Frame.forCall mi (xs.map Val.i32) []
    Steps P host ⟨s, f, expression (w.body sx)⟩ ⟨s, f, r.toAdmin⟩ := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> cases w <;>
    simp only [Word.spec?, reduceCtorEq, Option.some.injEq] at h <;> subst r
  · exact .refl
  · exact assert_steps sx x
  · exact divmod_steps sx x y
  · exact quot_steps sx x y

end Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs
