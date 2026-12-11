module

public import Silmaril.Calculi.ForspImplementations.Elgot.Defs
public import Silmaril.Calculi.ForspImplementations.Refinement
import Silmaril.Proofs.Calculi.ForspImplementations.Elgot

/-! # Naturality of unbounded execution and value extraction -/

public section
namespace Silmaril.Calculi

open Forsp ForspElgot Elgot

universe u

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

namespace ForspElgot.Interpretation

variable {A B : Carriers} [DecidableEq A.S] [DecidableEq B.S]
variable [EnvOps A.S A.Value A.E] [StackOps A.Value A.K]
variable [EnvOps B.S B.Value B.E] [StackOps B.Value B.K]

/-- Change both the recursive state and the final observation.
A commuting one-step square suffices for the chosen complete iteration. -/
theorem config_of_step (I : Interpretation A m) (J : Interpretation B m)
    (k : A.Config → B.Config) (r : A.Result → B.Result) (o : A.Outcome → B.Outcome)
    (hc : ∀ v, classify (r v) = Sum.map o k (classify v))
    (hs : ∀ c, stepM J.rules J.handler (k c) = r <$> stepM I.rules I.handler c) (c : A.Config) :
    J.config (k c) = o <$> I.config c :=
  Implementation.Proofs.configMap I J k r o hc hs c

variable [LawfulEnv A.S A.Value A.E] [LawfulStack A.Value A.K]
variable {I : Interpretation A m} {J : Interpretation A.observed m}

theorem Projects.config (hp : I.Projects J) (c : A.Config) :
    J.config (c.view id) = A.viewOutcome <$> I.config c :=
  config_of_step I J (fun x => x.view id) (fun y => y.view id) A.viewOutcome
    (fun r => by cases r <;> rfl) (Implementation.Proofs.stepView hp) c

theorem Projects.expression (hp : I.Projects J) (b : A.Value) (st : A.Store) :
    J.eval b (st.view id) = A.viewValue <$> I.eval b st :=
  Implementation.Proofs.evalMap I J _ _ Implementation.Proofs.valueView b st b _
    (hp.config ⟨.code b, st, []⟩)

end ForspElgot.Interpretation

namespace Forsp.Map

variable {S D P W T U Q X : Type} (f : Map S D P W T U Q X)

theorem valueResult_map (o : (Carriers.lists S D P W).Outcome) :
    valueResult (f.outcome o) = f.valueObservation (valueResult o) := by
  cases o with
  | error => rfl
  | ok st => obtain ⟨e, xs, w⟩ := st; cases xs <;> rfl

variable {f} [DecidableEq S] [DecidableEq T]
variable {I : Interpretation (.lists S D P W) m} {J : Interpretation (.lists T U Q X) m}

/-- The alphabet/world map and the two effectful handlers commute. -/
theorem Respects.elgot_config (hr : f.Respects I.rules J.rules)
    (hh : f.CommutesM I.handler J.handler) (c : ListConfig S D P W) :
    J.config (f.config c) = f.outcome <$> I.config c :=
  Interpretation.config_of_step I J f.config f.result f.outcome
    (fun r => by cases r <;> rfl) (hr.stepM hh) c

/-- Compare stateful expressions at related inputs, keeping the residual
store on success, extraction underflow, and machine failure. -/
theorem Respects.elgot_expression (hr : f.Respects I.rules J.rules)
    (hh : f.CommutesM I.handler J.handler) (b : Obj S D P) (st : ListStore S D P W) :
    J.eval (f.obj b) (f.store st) = f.valueObservation <$> I.eval b st :=
  Implementation.Proofs.evalMap I J _ _ f.valueResult_map b st _ _
    (hr.elgot_config hh ⟨.code b, st, []⟩)

end Forsp.Map

namespace Forsp.LawfulImplementation

variable {I J : LawfulImplementation}

omit [Iterate m] [LawfulElgotMonad m] in
theorem projects (I : LawfulImplementation) :
    (I.machine.elgot m).Projects (I.portableElgot m) := by
  refine ⟨rfl, fun p st => ?_⟩
  simp only [portableElgot, Implementation.elgot, map_pure, I.agrees p st]

omit [Iterate m] [LawfulElgotMonad m] in
theorem elgot_commutes (f : Hom I J) :
    f.map.CommutesM (I.portableElgot m).handler (J.portableElgot m).handler := by
  intro p st
  simp only [portableElgot, map_pure, commutes f p st]

/-- Naturality on actual backends, which can have unrelated storage types. -/
theorem elgot_config (f : Hom I J) {c : I.machine.types.Config} {d : J.machine.types.Config}
    (h : d.view id = f.map.config (c.view id)) :
    J.machine.types.viewOutcome <$> (J.machine.elgot m).config d =
      f.map.outcome <$> (I.machine.types.viewOutcome <$> (I.machine.elgot m).config c) := by
  rw [← (J.projects (m := m)).config, ← (I.projects (m := m)).config, h]
  exact f.respects.elgot_config (elgot_commutes f) _

theorem elgot_expression (f : Hom I J) (b : I.machine.types.Value)
    {s : I.machine.types.Store} {t : J.machine.types.Store}
    (h : t.view id = f.map.store (s.view id)) :
    J.machine.types.viewValue <$> (J.machine.elgot m).eval (f.map.obj b) t =
      f.map.valueObservation <$> (I.machine.types.viewValue <$> (I.machine.elgot m).eval b s) := by
  rw [← (J.projects (m := m)).expression, ← (I.projects (m := m)).expression, h]
  exact f.respects.elgot_expression (elgot_commutes f) _ _

end Forsp.LawfulImplementation
end Silmaril.Calculi
