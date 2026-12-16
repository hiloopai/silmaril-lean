module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Effect
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Guard.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! Compose forward simulation and conditional reflection along the same selected path. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs

open Core Numerics
variable {H : Type} {P : Profile} {host : HostSemantics H} {s u t : Store H} {f g : Frame}
  {r : Result} {Q : Prop} {e cond yes no : Expr} {k : Cell}

/-- Reflection requires the provider contract. Forward execution only needs
the particular call and postcondition recorded by the effect. -/
structure Matches (P : Profile) (host : HostSemantics H) (Q : Prop)
    (s : Store H) (f : Frame) (e : Expr) (R : Store H → Frame → Result → Prop) : Prop where
  steps : ∀ {t g r}, R t g r → Steps P host ⟨s, f, expression e⟩ ⟨t, g, r.toAdmin⟩
  reflect : Q → ∀ {t g r}, Steps P host ⟨s, f, expression e⟩ ⟨t, g, r.toAdmin⟩ → R t g r
  exits : Q → ResultExits P host 1 ⟨s, f, expression e⟩

variable {R S : Store H → Frame → Result → Prop}

theorem Matches.congr (h : Matches P host Q s f e R) (eq : ∀ t g r, R t g r ↔ S t g r) :
    Matches P host Q s f e S :=
  ⟨fun run => h.steps ((eq _ _ _).mpr run), fun q _ _ _ run => (eq _ _ _).mp (h.reflect q run), h.exits⟩

@[expose] def status (s : Store H) (f : Frame) (x : Status) (t : Store H) (g : Frame) (r : Result) : Prop :=
  t = s ∧ g = f ∧ r = .values [.i32 x.code]

theorem answer (x : Status) : Matches P host Q s f (Step.answer x) (status s f x) := by
  have quiet : ∀ c, ¬Core.Step P host ⟨s, f, expression (Step.answer x)⟩ c :=
    fun _ => Core.Step.result_stuck (.values [.i32 x.code])
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact .refl
  · intro _ t g r run
    have eq := (Register.Forced.ends .refl quiet (fun _ => Core.Step.result_stuck r)).mp run
    obtain ⟨es, ef, er⟩ := Config.mk.inj eq
    refine ⟨es, ef, ?_⟩
    change r.toAdmin = (Result.values [.i32 x.code]).toAdmin at er
    simpa only [SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin, Option.some.injEq]
      using congrArg SingleThreaded.Exec.codeOutcome? er
  · intro _
    apply Inversion.Structured.resultExits_of_atRest
    intro z run done
    rw [(Register.Forced.ends .refl quiet done).mp run]
    exact ⟨.values [.i32 x.code], rfl⟩

theorem guard_steps {rel : Store H → Cell → Prop}
    (read : Guard.Spec P host s f cond rel) (choice : rel u k)
    (run : Steps P host ⟨u, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (Step.branch cond yes no)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [Step.branch, expression, List.map_append]
  apply (read _ _ (fun _ => Core.Step.result_stuck r)).mpr
  refine ⟨u, k, choice, ?_⟩
  exact (Inversion.Structured.if_iff (args := []) (ps := []) (rs := [.i32]) rfl rfl
    (LabelExit.result (n := 1) (cont := []) r)).mpr ⟨r.toAdmin, run, .result r⟩

theorem branch (read : ∀ rest, Register.Forced P host ⟨s, f, expression cond ++ rest⟩
    ⟨s, f, constI32 k :: rest⟩)
    (leaf : Matches P host Q s f (if k = 0 then no else yes) R) :
    Matches P host Q s f (Step.branch cond yes no) R :=
  ⟨fun h => guard_steps (Guard.forced_spec read) ⟨rfl, rfl⟩ (leaf.steps h),
    fun q _ _ _ run => leaf.reflect q ((Guard.forced_iff read (leaf.exits q)).mp run),
    fun q => Guard.forced_exits read (leaf.exits q)⟩

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Proofs
