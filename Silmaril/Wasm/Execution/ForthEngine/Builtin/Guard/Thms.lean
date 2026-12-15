module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Builtin.Guard.Basic

/-! # Exact finite results of structured checks before a builtin call -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {cond yes no : Expr} {rel : Store H → Cell → Prop} {r : Result} {k : Cell}

/-- The guard can change the store. Each reachable arm must leave its label only by a result. -/
theorem guard_iff (read : Spec P host s f cond rel)
    (leaves : ∀ u v, rel u v →
      ResultExits P host 1 ⟨u, f, expression (if v = 0 then no else yes)⟩) :
    Steps P host ⟨s, f, expression (Step.branch cond yes no)⟩ ⟨t, g, r.toAdmin⟩ ↔
      ∃ u v, rel u v ∧
        Steps P host ⟨u, f, expression (if v = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.guard_iff read leaves

/-- Preserve the exit property through an enclosing test. -/
theorem guard_exits (read : Spec P host s f cond rel)
    (leaves : ∀ u v, rel u v →
      ResultExits P host 1 ⟨u, f, expression (if v = 0 then no else yes)⟩) :
    ResultExits P host 1 ⟨s, f, expression (Step.branch cond yes no)⟩ :=
  Proofs.guard_exits read leaves

/-- A deterministic, read-only guard admits a singleton outcome relation. -/
theorem forced_spec (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩) : Spec P host s f cond (fun u v => u = s ∧ v = k) :=
  Proofs.forced_spec read

/-- Eliminate a read-only test without restricting its selected arm to deterministic execution. -/
theorem forced_iff (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    Steps P host ⟨s, f, expression (Step.branch cond yes no)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ :=
  Proofs.forced_iff read leaf

theorem forced_exits (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    ResultExits P host 1 ⟨s, f, expression (Step.branch cond yes no)⟩ :=
  Proofs.forced_exits read leaf

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard
