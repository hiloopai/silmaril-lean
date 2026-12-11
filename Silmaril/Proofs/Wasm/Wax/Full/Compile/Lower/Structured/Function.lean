module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured.Body

@[expose] public section

/-! # Parameters, body and inline exports of a function -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.Structured

private def enter (s : LState) (p : Located (Option Ident × ValType)) : LState :=
  match p.desc.1 with
  | some x => let (w, ns) := s.ns.add x.desc; { s with ns, locals := (x.desc, w) :: s.locals }
  | none => s

private theorem keys (ps : List (Located (Option Ident × ValType))) (s : LState) :
    (ps.foldl enter s).locals.map Prod.fst =
      (ps.filterMap (·.desc.1.map (·.desc))).reverse ++ s.locals.map Prod.fst := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases hp : p.desc.1 <;> simp [hp, enter]

theorem function (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (label : Option Label) {is : List TypedInstr} {Δ : List String}
    (ok : Body T (parameters sign) is Δ) :
    ∃ locals code, ∀ attrs, lowerFuncWith (lanesWith L) T name typ sign is attrs label = (do
      let ns ← exports name.desc attrs
      let tu : Target.TTypeUse :=
        (typ.map (index T.info.remap), sign.map (funcType T.info.remap))
      pure (.func (some name.desc) tu locals code ns (compilationPriority attrs))) := by
  let ps := (sign.map (·.params)).getD []
  let s : LState := { retLabel := label.map (·.desc, 0), labels := (label.map (·.desc)).toList }
  have hs : (ps.foldl enter s).locals.map Prod.fst = parameters sign := by
    rw [keys]
    exact List.append_nil _
  obtain ⟨cs, t, he, _⟩ := bodyRuns L ok _ hs
  refine ⟨t.allocated.reverse, cs.flatten, fun attrs => ?_⟩
  unfold lowerFuncWith
  dsimp only
  erw [he]
  cases exports name.desc attrs <;> rfl

private theorem mapM_ok {α β : Type} (f : α → Except String β) (xs : List α) :
    (∃ ys, xs.mapM f = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y := by
  induction xs with
  | nil => simp [List.mapM_nil, pure, Except.pure]
  | cons x xs ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases f x <;> cases xs.mapM f <;> simp [bind, Except.bind, pure, Except.pure]

private theorem exports_ok (name : String) (attrs : List Attribute) :
    (∃ ns, exports name attrs = .ok ns) ↔ ValidExports attrs := by
  unfold exports ValidExports
  rw [mapM_ok]
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    and_imp]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  cases a.value with
  | none => simp [exportName]
  | some i =>
    obtain ⟨d, _, _⟩ := i
    cases d <;> simp [exportName, stringValue?]
    split <;> simp_all

theorem success_iff (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (attrs : List Attribute) (label : Option Label)
    {is : List TypedInstr} {Δ : List String} (ok : Body T (parameters sign) is Δ) :
    (∃ f, lowerFuncWith (lanesWith L) T name typ sign is attrs label = .ok f) ↔
      ValidExports attrs := by
  obtain ⟨_, _, he⟩ := function L T name typ sign label ok
  rw [he, ← exports_ok name.desc]
  cases exports name.desc attrs <;> simp [bind, Except.bind, pure, Except.pure]

theorem error_iff (L : GC.LEnv) (T : Typing) (name : Ident) (typ : Option Ident)
    (sign : Option FuncType) (attrs : List Attribute) (label : Option Label)
    {is : List TypedInstr} {Δ : List String} (ok : Body T (parameters sign) is Δ) (msg : String) :
    lowerFuncWith (lanesWith L) T name typ sign is attrs label = .error msg ↔
      exports name.desc attrs = .error msg := by
  obtain ⟨_, _, he⟩ := function L T name typ sign label ok
  rw [he]
  cases exports name.desc attrs <;> simp [bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured
