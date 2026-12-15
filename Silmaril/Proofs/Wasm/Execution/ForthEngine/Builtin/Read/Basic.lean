module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.ForthEngine.Step.Thms

/-! # Simulating a sequence of stack loads -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {im : Image} {inputs : Nat}

private theorem loads (indices : List Nat) (read : Nat → Expr) (value : Nat → Val)
    (each : ∀ i ∈ indices, EvalExpr P host s f (read i) s f [value i]) :
    EvalExpr P host s f (indices.flatMap read) s f (indices.map value) := by
  induction indices with
  | nil => exact .refl
  | cons i is ih =>
    have first := Steps.ctxtInstrs (vs := []) (rest := expression (is.flatMap read))
      (each i (by simp))
    have rest := Steps.ctxtInstrs (vs := [value i]) (rest := [])
      (ih (fun j hj => each j (List.mem_cons_of_mem i hj)))
    simp only [List.append_nil] at rest
    simpa [EvalExpr, expression, vals] using first.trans rest

theorem steps (mem : s.mem? f ⟨0⟩ = some (ma, mi)) (rep : Memory.Rep mi im)
    (fits : ∀ i : Nat, i < inputs →
      (Loc.slot .data (im (.hdr .sp) - BitVec.ofNat 32 inputs + BitVec.ofNat 32 i)).fits mi.pages) :
    EvalExpr P host s f (emit inputs) s f
      (Words.operands (cells (im (.hdr .sp) - BitVec.ofNat 32 inputs) im inputs)) := by
  simp only [emit, cells, Words.operands, List.reverse_reverse, List.map_map]
  apply loads
  intro i hi
  have safe : (Step.Term.slot .data (Write.slot inputs i)).safe im [] mi.pages :=
    ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, fits i (List.mem_range.mp hi)⟩
  exact Step.term_eval mem rep.positive rep.limit (fun _ h => rep.load h) (by simp) safe

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Proofs
