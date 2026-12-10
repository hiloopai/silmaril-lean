module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Tests

open Core Core.Dynamics Preexec PreexecSmt.FiniteValuations Silmaril.Logic.Smt

private def intTy : Ctype := .mk [] (.basic (.integer (.signed .int)))
private def s : Source Unit where
  input := ⟨⟨[]⟩, 1, .none⟩
  ptr := ⟨⟨[]⟩, 2, .none⟩
  ty := intTy
  order := .acquire
  pol := .pos
  loc := .unknown
  payload := ()
  otherwise := .mk [] (.loaded .integer) (.val (.loaded (.unspecified intTy)))

private def deps : DependencyCandidates := ⟨[], [], []⟩
private def out := CheckedMetadata.generate [s.input] 0 s.expr deps
private def r := out.get (by decide +kernel)
private theorem generated : CheckedMetadata.generate [s.input] 0 s.expr deps = some r := by
  change out = some r
  simp [r]
private def p := r.generated.preexec
private def loc : Cat.Matrix (ids p).length := fun _ _ => true
private def val : BaseWitness.ValueFacts (ids p).length :=
  ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩
private def env (b : Bool) := (∅ : Env).insert s.input (boolean b)
private theorem binding (b : Bool) : (env b).lookup s.input = some (boolean b) := Map.lookup_insert _ _ _

-- A true cell realizes the source trace and a single active load before RF checking.
example (file : Program) (ρ : Model) (ht : ρ (Selected.tagName 0) = .bool true) :
    InitializedGuardReadout.Trace file 1 (fun _ => none) (env true) [] s.expr [(([0], s.load), env true)] ∧
    (ids p).filter (activeB p (Selected.decodeTags r.plan.keys.length ρ)) = [0] ∧
    ((r.metadata loc val).event ⟨0, by decide +kernel⟩) = ⟨.ordinary 0, .load .acquire⟩ := by
  have t := readout generated file _ 0 (binding true) ht
  exact ⟨(t.trace _).mpr rfl, t.active, ((t.vertex ⟨0, by decide +kernel⟩).2.2 loc val).1⟩

example : ¬ ∃ ρ, AtInput r loc val true ρ := no_writer loc val generated

-- The inactive row still has a selector and positive clock.
private theorem off : ∃ ρ, AtInput r loc val false ρ := by
  let w : WitnessSmt.Choices (ids p).length := ⟨id, fun _ => 1⟩
  apply (sat_iff loc val generated false).mpr
  refine ⟨w, by decide +kernel, [true, true, true, true, true], ?_, rfl⟩
  let checks := Cat.RC11.program.evalChecks (((r.metadata loc val).fixed fun _ => false).env w)
  have hc : (match checks with
    | .ok bs => bs == [true, true, true, true, true]
    | .error _ => false) = true := by decide +kernel
  change checks = _
  cases h : checks with
  | ok bs => simp [h] at hc; rw [hc]
  | error _ => simp [h] at hc

example (file : Program) : ∃ ρ, AtInput r loc val false ρ ∧
    InitializedGuardReadout.Trace file 1 (fun _ => none) (env false) [] s.expr [] ∧
    (ids p).filter (activeB p (Selected.decodeTags r.plan.keys.length ρ)) = [] := by
  obtain ⟨ρ, hm⟩ := off
  have t := ((holds_iff loc val generated file _ 0 (binding false) ρ).mp hm).2.1
  exact ⟨ρ, hm, (t.trace _).mpr rfl, t.active⟩

-- The unrestricted script can hold while a supplied environment takes the opposite arm.
example (file : Program) : ∃ (ρ : Model) (localEnv : Env), (Selected.script (r.metadata loc val)).Holds ρ ∧
    localEnv.lookup s.input = some (boolean false) ∧
    InitializedGuardReadout.Trace file 1 (fun _ => none) localEnv [] s.expr [] ∧
    Selected.decodeTags r.plan.keys.length ρ = (fun _ => false) ∧
    evalUpdate ∅ 1 file (.mk s.guardAnn () (.sym s.input)) (env true) = .ok (boolean true) ∧
    ¬ AtInput r loc val true ρ := by
  obtain ⟨ρ, hm⟩ := off
  obtain ⟨_, localEnv, he, realize⟩ := realizes loc val generated hm.1
  have t := realize file 0
  refine ⟨ρ, localEnv, hm.1, he, (t.trace _).mpr rfl, t.decoded, ?_, fun h => no_writer loc val generated ⟨ρ, h⟩⟩
  simp [evalUpdate, binding]
  rfl

-- A default-false decoder value alone does not witness the required Boolean tag.
example : Selected.decodeTags 1 (fun _ => .int 0) 0 = false ∧
    ¬ AtInput r loc val false (fun _ => .int 0) := by
  refine ⟨rfl, fun h => ?_⟩
  cases h.2

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Tests
