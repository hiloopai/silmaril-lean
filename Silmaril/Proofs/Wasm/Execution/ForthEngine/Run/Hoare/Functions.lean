module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Hoare.Bodies

/-! # Lifting body specifications through the function frame -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
open Core Logic.Hoare Numerics Validation
open Logic.Core (Outcome)

variable {H : Type} {P : Profile} {host : HostSemantics H} {mode : Corr}
variable {ready : Store H → Prop} {call : Store H → Store H → Result → Prop}
variable {addr a : Nat} {fi : FuncInst H} {ty : TypeIdx} {step : FuncIdx}

private theorem exitPost {s t : Store H} {fuel : Option Nat} {f g : Frame} {us : List Val}
    {R : Store H → Outcome → Prop} {o : Outcome} (k : Nat)
    (h : runnerPost call fuel s t o) (hr : R t o) :
    bodyPostK P host 1 f us (callPost f us R) k t g o ∧
      bodyPostT P host 1 f us (callPost f us R) t g o := by
  cases o with
  | normal vs =>
    obtain ⟨x, rfl, _⟩ := h
    constructor <;> exact ⟨rfl, rfl, .inl ⟨[.i32 x], rfl, hr⟩⟩
  | trap => constructor <;> exact ⟨rfl, .inr (.inl ⟨rfl, hr⟩)⟩
  | throw e => constructor <;> exact ⟨rfl, .inr (.inr ⟨e, rfl, hr⟩)⟩
  | br | ret | tail | tailNull => exact h.elim

private theorem ofBody {S : FSpec H} {fn : Func} {ps : Ty (.list .val)}
    (lookup : ∀ s args, S.pre s args → s.funcs[a]? = some fi)
    (code : fi.code = .wasm fn) (sig : Expand fi.type (.func ps (.cons .i32 .nil)))
    (arity : ∀ s args, S.pre s args → args.length = ps.length)
    (body : ∀ s args, S.pre s args → ∃ fuel,
      Wp mode P host s (Frame.forCall fi.module args fn.locals) (expression fn.body)
        (fun t _ => runnerPost call fuel s t) ∧
      ∀ t o, runnerPost call fuel s t o → S.post s args t o) :
    Valid mode P host a S := by
  cases mode with
  | part =>
    rintro (_ | k)
    · intro _ _ _ _ _ _ _; trivial
    refine FSpecAt.of_body lookup code sig arity ?_
    intro s args pre f us
    obtain ⟨_, wp, post⟩ := body s args pre
    exact (wp k).post_mono fun t _ o h => (exitPost k h (post t o h)).1
  | total =>
    refine TFSpecAt.of_body lookup code sig arity ?_
    intro s args pre f us
    obtain ⟨_, wp, post⟩ := body s args pre
    exact TSafe.post_mono wp fun t _ o h => (exitPost 0 h (post t o h)).2

theorem runValid (bind : StepBinding ready fi.module step addr)
    (valid : Valid mode P host addr (stepSpec ready call))
    (code : fi.code = .wasm (runFunc ty step))
    (sig : Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))) :
    Valid mode P host a (runSpec ready call a fi) := by
  refine ofBody (call := call) (fun _ _ h => h.1) code sig ?_ ?_
  · rintro s _ ⟨_, _, x, rfl⟩
    rfl
  · rintro s _ ⟨_, hs, x, rfl⟩
    exact ⟨some x.toNat, run bind valid hs x, fun _ _ h => ⟨x, rfl, h⟩⟩

theorem driveValid (bind : StepBinding ready fi.module step addr)
    (valid : FSpecValid P host addr (stepSpec ready call))
    (code : fi.code = .wasm (driveFunc ty step))
    (sig : Expand fi.type (.func .nil (.cons .i32 .nil))) :
    FSpecValid P host a (driveSpec ready call a fi) := by
  refine ofBody (mode := .part) (call := call) (fun _ _ h => h.1) code sig ?_ ?_
  · rintro s _ ⟨_, _, rfl⟩
    rfl
  · rintro s _ ⟨_, hs, rfl⟩
    exact ⟨none, drive bind valid hs, fun _ _ h => h⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
