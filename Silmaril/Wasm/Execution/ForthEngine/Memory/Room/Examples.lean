module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Examples
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # One slot past the first page, with success, refusal and abrupt continuations -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Examples

open Core Numerics Room

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {ma : Nat} {vs : List Val} {rest : List Admin}

private theorem literal (i : Cell) : NeedInv P host s f [.intConst .i32 i] i := by
  intro vs rest z _ h
  rw [vals_append]
  exact h

private theorem one : firstPage.pages = 1 := by
  simp [firstPage, MemInst.pages, ByteArray.size, Execution.Memory.pageSize]

private theorem short : firstPage.pages < required 4095 := by rw [one]; decide

private theorem canGrow : CanGrow firstPage 1 := by
  rw [CanGrow, one]
  simp [firstPage, mt]

/-- The first slot on the second page can be allocated even though
the nondeterministic profile also permits refusal at the same address. -/
theorem two_grants (ma : Nat) :
    (∃ out, Grant (.spec) ma firstPage 4095 (some out)) ∧ Grant (.spec) ma firstPage 4095 none := by
  obtain ⟨out, hg⟩ := Option.ne_none_iff_exists'.mp ((firstPage_rep.grow_none_iff 1).not.mpr (not_not.mpr canGrow))
  exact ⟨⟨out, .grow short (by rw [one]; exact hg) True.intro⟩, .fail short (.inl True.intro)⟩

/-- The same emitted expression can produce two different flags and stores. -/
theorem two_outcomes (hm : s.mem? f ⟨0⟩ = some (ma, firstPage)) :
    (∃ out, out.pages = 2 ∧
      EvalExpr (.spec) host s f (emit [.intConst .i32 4095]) (s.setMem ma out) f [.i32 0]) ∧
    EvalExpr (.spec) host s f (emit [.intConst .i32 4095]) s f [.i32 1] := by
  obtain ⟨⟨out, ok⟩, no⟩ := two_grants ma
  have eval {x} := emit_eval (P := .spec) (host := host) (out := x) (need := [.intConst .i32 4095])
    (i := 4095) .refl hm (by decide) rfl firstPage_rep.limit
  exact ⟨⟨out, by rw [ok.pages, one]; decide, eval ok⟩, eval no⟩

/-- Even when the second page fits, the oracle can force refusal. -/
example (hm : s.mem? f ⟨0⟩ = some (ma, firstPage)) {z : Config H}
    (hz : ∀ d, ¬ Step (.deterministic (fun _ _ _ _ => true)) host z d)
    (hs : Steps (.deterministic (fun _ _ _ _ => true)) host
      ⟨s, f, expression (emit [.intConst .i32 4095])⟩ z) :
    z = ⟨s, f, [constI32 1]⟩ := by
  obtain ⟨out, g, rfl⟩ := (emit_iff (literal 4095) .refl hm (by decide) rfl firstPage_rep.limit hz).mp hs
  rw [g.unique (.fail short (.inl rfl))]
  rfl

/-- At slot 8191 the declared maximum of two pages prevents growth,
even with an oracle that never refuses. -/
example : Grant (.deterministic (fun _ _ _ _ => false)) ma firstPage 8191 none :=
  (Grant.none_iff rfl (by decide)).mpr ⟨by rw [one]; decide, .inr ⟨2, rfl, by decide⟩⟩

/-- All Core results, including traps and throws, retain the store of the
actual continuation after the space check. -/
example (hm : s.mem? f ⟨0⟩ = some (ma, firstPage)) (r : Result) :
    Steps P host ⟨s, f, vals vs ++ expression (emit [.intConst .i32 4095]) ++ rest⟩ ⟨t, g, r.toAdmin⟩ ↔
      ∃ out, Grant P ma firstPage 4095 out ∧
        Steps P host ⟨postStore s ma out, f, vals (vs ++ [.i32 (flag out)]) ++ rest⟩ ⟨t, g, r.toAdmin⟩ :=
  emit_seq_iff (literal 4095) .refl hm (by decide) rfl firstPage_rep.limit (fun _ => Step.result_stuck r)

example (hm : s.mem? f ⟨0⟩ = some (ma, firstPage)) (ws : List Val) :
    Steps P host ⟨s, f, vals vs ++ expression (emit [.intConst .i32 4095]) ++ rest⟩
      ⟨t, g, vals ws ++ [.plain .return_]⟩ ↔
      ∃ out, Grant P ma firstPage 4095 out ∧
        Steps P host ⟨postStore s ma out, f, vals (vs ++ [.i32 (flag out)]) ++ rest⟩
          ⟨t, g, vals ws ++ [.plain .return_]⟩ :=
  emit_seq_iff (literal 4095) .refl hm (by decide) rfl firstPage_rep.limit (fun _ => Step.return_vals_stuck)

end Silmaril.Wasm.Execution.ForthEngine.Memory.Examples
