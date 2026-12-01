module

public import Silmaril.Machine.DriverBag.Defs

namespace Silmaril.Machine.DriverBag.Proofs

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Imports : Signature.{0, 0}} {World View A Event : Type}
variable {env : Behavior Imports World Event} {spec : Contract Imports View Event}
variable {rep : World → View → Prop}

public theorem hasReturn {p : Program Imports A} {w : World} (h : p.Total env w) :
    ∃ log a final, p.Runs env w log a final := by
  induction h with
  | ret => exact ⟨[], _, _, .ret⟩
  | call progress _ ih =>
    obtain ⟨_, _, _, invoke⟩ := env.hasReturn progress
    obtain ⟨_, _, _, rest⟩ := ih invoke
    exact ⟨_, _, _, .call invoke rest⟩

public theorem sound (provider : spec.Correct env rep) {p : Program Imports A} {v post}
    (safe : p.Safe spec v post) {w} (related : rep w v) :
    p.Total env w ∧
      ∀ {log a final}, p.Runs env w log a final → ∃ v', post log a v' ∧ rep final v' := by
  induction safe generalizing w with
  | ret done =>
    refine ⟨.ret, ?_⟩
    intro _ _ _ run
    cases run
    exact ⟨_, done, related⟩
  | call ready _ ih =>
    refine ⟨.call (provider.progress related ready) ?_, ?_⟩
    · intro _ _ _ invoke
      obtain ⟨_, allowed, hmid⟩ := provider.returns related ready invoke
      exact (ih allowed hmid).1
    · intro _ _ _ run
      cases run with
      | call invoke rest =>
        obtain ⟨_, allowed, hmid⟩ := provider.returns related ready invoke
        exact (ih allowed hmid).2 rest

variable {Exports : Signature.{0, 0}} {State Other Deep : Type}

public theorem refines_trans {low : Behavior Exports State Event}
    {mid : Behavior Exports Other Event} {high : Behavior Exports Deep Event}
    {r : State → Other → Prop} {s : Other → Deep → Prop}
    (h₁ : Refines low mid r) (h₂ : Refines mid high s) :
    Refines low high (fun x z => ∃ y, r x y ∧ s y z) where
  returns
    | ⟨_, xy, yz⟩, run =>
      let ⟨_, midRun, midRep⟩ := h₁.returns xy run
      let ⟨_, highRun, highRep⟩ := h₂.returns yz midRun
      ⟨_, highRun, _, midRep, highRep⟩
  progress
    | ⟨_, xy, yz⟩, total => h₁.progress xy (h₂.progress yz total)

public theorem correct_of_refines {spec : Contract Exports View Event}
    {impl : Behavior Exports State Event} {model : Behavior Exports Other Event}
    {r : State → Other → Prop} {s : Other → View → Prop}
    (correct : spec.Correct model s) (refines : Refines impl model r) :
    spec.Correct impl (fun x v => ∃ y, r x y ∧ s y v) where
  returns
    | ⟨_, xy, yv⟩, ready, run =>
      let ⟨_, modelRun, modelRep⟩ := refines.returns xy run
      let ⟨_, allowed, viewRep⟩ := correct.returns yv ready modelRun
      ⟨_, allowed, _, modelRep, viewRep⟩
  progress
    | ⟨_, xy, yv⟩, ready => refines.progress xy (correct.progress yv ready)

end Silmaril.Machine.DriverBag.Proofs
