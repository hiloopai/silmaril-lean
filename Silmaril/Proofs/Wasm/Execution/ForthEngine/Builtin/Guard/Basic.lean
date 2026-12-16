module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Defs
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Abstract.HostCall.Thms

/-! # Factoring the store and condition out of structured Core tests -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Proofs

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {cond yes no : Expr} {rel : Store H → Cell → Prop} {r : Result} {k : Cell}

private abbrev br (yes no : Expr) : Admin := .plain (.if_ (.value (.num (.int .i32))) yes no)

private theorem if_iff
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    Steps P host ⟨s, f, [constI32 k, br yes no]⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ :=
  Inversion.Structured.if_result_iff (args := []) (ps := []) (rs := [.i32]) rfl rfl leaf

private theorem if_exits
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    ResultExits P host 1 ⟨s, f, [constI32 k, br yes no]⟩ := by
  intro z out run exit
  obtain ⟨b, body, inner⟩ := (Inversion.Structured.if_iff
    (args := []) (ps := []) (rs := [.i32]) (bt := .value (.num (.int .i32))) rfl rfl exit).mp run
  obtain ⟨r, eq⟩ := leaf body inner
  change b = r.toAdmin at eq
  rw [eq] at inner
  exact ⟨r, inner.of_result⟩

private theorem branch_code :
    expression (Step.branch cond yes no) = expression cond ++ [br yes no] :=
  List.map_append

theorem guard_iff (read : Spec P host s f cond rel)
    (leaves : ∀ u v, rel u v →
      ResultExits P host 1 ⟨u, f, expression (if v = 0 then no else yes)⟩) :
    Steps P host ⟨s, f, expression (Step.branch cond yes no)⟩ ⟨t, g, r.toAdmin⟩ ↔
      ∃ u v, rel u v ∧
        Steps P host ⟨u, f, expression (if v = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [branch_code, read _ _ (fun _ => Core.Step.result_stuck r)]
  constructor
  · rintro ⟨u, v, hv, h⟩
    exact ⟨u, v, hv, (if_iff (leaves u v hv)).mp h⟩
  · rintro ⟨u, v, hv, h⟩
    exact ⟨u, v, hv, (if_iff (leaves u v hv)).mpr h⟩

theorem guard_exits (read : Spec P host s f cond rel)
    (leaves : ∀ u v, rel u v →
      ResultExits P host 1 ⟨u, f, expression (if v = 0 then no else yes)⟩) :
    ResultExits P host 1 ⟨s, f, expression (Step.branch cond yes no)⟩ := by
  intro z out run exit
  rw [branch_code, read _ _ (Abstract.labelExit_stuck exit)] at run
  obtain ⟨u, v, hv, h⟩ := run
  exact if_exits (leaves u v hv) h exit

theorem forced_spec (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩) : Spec P host s f cond (fun u v => u = s ∧ v = k) := by
  intro rest z quiet
  rw [(read rest).reaches quiet]
  simp

theorem forced_iff (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    Steps P host ⟨s, f, expression (Step.branch cond yes no)⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [branch_code, (read _).reaches (fun _ => Core.Step.result_stuck r)]
  exact if_iff leaf

theorem forced_exits (read : ∀ rest, Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩)
    (leaf : ResultExits P host 1 ⟨s, f, expression (if k = 0 then no else yes)⟩) :
    ResultExits P host 1 ⟨s, f, expression (Step.branch cond yes no)⟩ := by
  apply guard_exits (forced_spec read)
  rintro _ _ ⟨rfl, rfl⟩
  exact leaf

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Proofs
