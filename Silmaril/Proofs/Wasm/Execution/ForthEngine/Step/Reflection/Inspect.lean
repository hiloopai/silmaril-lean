module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Result
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Step.Reflection.Extend
import Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Operand.Thms

/-! Exact results of resident header reads and the guarded stack query. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs

open Core

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {i : Cell}

theorem header_reflects (h : Header)
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im) :
    Reflects P host ⟨s, f, expression (Term.hdr h).emit⟩
      (fun t g r => t = s ∧ g = f ∧ r = .values [.i32 (im (.hdr h))]) := by
  have path := term_forced (P := P) (host := host) (t := .hdr h) (args := [])
    (vs := []) (rest := []) hm hr.positive hr.limit (fun _ => hr.load) rfl trivial
  simp only [List.append_nil] at path
  apply Reflects.of_forced (r := .values [.i32 (im (.hdr h))]) path
  exact ⟨rfl, rfl, rfl⟩

theorem peek_reflects (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hr : Memory.Rep mi im)
    (live : Live im mi.pages) (ha : f.locals.take 1 = [some (.i32 i)]) :
    Reflects P host ⟨s, f, expression peekBody⟩
      (fun t g r => t = s ∧ g = f ∧ r = .values [.i64 (peekValue im i)]) := by
  apply Reflects.comparison (args := [i]) (op := .lt) (x := .arg ⟨0⟩) (y := sp)
    hm hr ha (show 0 < 1 by decide) trivial
  change Reflects P host ⟨s, f, expression (if decide (i.toNat < (im (.hdr .sp)).toNat) then
    peekCell.emit ++ [.convert (.extend .unsigned)] else [.intConst .i64 (-1)])⟩ _
  by_cases hi : i.toNat < (im (.hdr .sp)).toNat
  · simp only [hi, decide_true, ↓reduceIte, peekValue]
    rw [expression, List.map_append]
    apply Reflects.prepend (term_forced (vs := []) (args := [i]) hm hr.positive hr.limit
      (fun _ => hr.load) ha (peek_safe live hi))
    apply Reflects.of_forced (r := .values [.i64 ((peekCell.eval im [i]).setWidth 64)])
      (extend_forced (vs := []) (rest := []) _)
    exact ⟨rfl, rfl, rfl⟩
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, peekValue]
    apply Reflects.of_forced (t := s) (g := f) (r := .values [.i64 (-1)]) .refl
    exact ⟨rfl, rfl, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Step.Reflection.Proofs
