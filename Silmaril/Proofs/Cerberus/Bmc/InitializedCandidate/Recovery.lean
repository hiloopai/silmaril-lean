module

public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate.Correctness
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.ScalarRfSmt.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate

open Silmaril.Cerberus Core
open Bmc Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat Bmc.InitializedCandidate
open Silmaril.Logic.Smt

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

private theorem init_integer (p : Profile σ param input keys e) : p.row.input.specifiedInteger = input.specifiedInteger :=
  congrArg (fun r : ScalarParamInit.Row => r.input.specifiedInteger)
    ((ScalarParamInit.project_iff param input p.row).mp p.projected).2.2

theorem recover (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (ρ : Model) (h : (p.scriptAt v obs loc).Holds ρ) :
    ∃ hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ,
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      p.Bounded v obs loc (WitnessSmt.decode ρ hr) (ScalarRfScript.decodeValues _ ρ) := by
  obtain ⟨hb, hi⟩ := (holds_base_iff p v obs loc ρ).mp h
  obtain ⟨ht, hr, hw, hc⟩ :=
    (ScalarRfScript.holds_iff p.table v (p.sites obs) (p.fixed v obs loc) rfl ρ).mp hb
  have hbase : WitnessSmt.WellTyped (ids p.metadata.preexec).length ρ :=
    List.all_eq_true.mpr (fun d hd => List.all_eq_true.mp ht d (List.mem_append_left _ hd))
  rw [init_integer p] at hi
  exact ⟨hr, WitnessSmt.decode_represents hbase hr, hw, hc, hi⟩

theorem holds_encode (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (h : p.Bounded v obs loc w values) :
    (p.scriptAt v obs loc).Holds (ScalarRfScript.encode w values) := by
  let x := p.fixed v obs loc
  let ρ := ScalarRfScript.encode w values
  have ht := ScalarRfScript.encode_sorted w values
  have ha : (ScalarRfScript.inputs x.active).Agrees (ScalarRfScript.declarations (ids p.metadata.preexec).length)
      ρ x.active values := by
    simpa only [ρ, ScalarRfScript.decode_encode] using ScalarRfScript.decode_agrees ht x.active
  apply (holds_base_iff p v obs loc ρ).mpr
  refine ⟨(ScalarRfScript.holds_iff_joint p.table (p.sites obs) x ρ).mpr ?_, ?_⟩
  · exact (ScalarRfSmt.joint_holds_iff p.table v (p.sites obs) x (fun _ => List.mem_append_left _) ht
      (ScalarRfScript.encode_represents w values) rfl ha).mpr ⟨h.1, h.2.1⟩
  · change (ScalarRfScript.decodeValues _ (ScalarRfScript.encode w values)).storePayload p.init = _
    rw [ScalarRfScript.decode_encode, init_integer p]
    exact h.2.2

theorem sat_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) (s : Script)
    (hs : p.script v obs = some s) : s.Sat ↔ ∃ loc, p.location obs = some loc ∧ ∃ w values, p.Bounded v obs loc w values := by
  obtain ⟨loc, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
  constructor
  · rintro ⟨ρ, hh⟩
    obtain ⟨hr, _, hb⟩ := recover p v obs loc ρ hh
    exact ⟨loc, hl, WitnessSmt.decode ρ hr, ScalarRfScript.decodeValues _ ρ, hb⟩
  · rintro ⟨loc', hl', w, values, hb⟩
    have he : loc = loc' := Option.some.inj (hl.symm.trans hl')
    subst loc'
    exact ⟨ScalarRfScript.encode w values, holds_encode p v obs loc w values hb⟩

theorem partition (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length) :
    (p.decodedMetadata v obs loc values).checkPartition = true := by
  apply List.all_eq_true.mpr
  intro i _
  have hi := (carrier p).1
  change ((((p.decodedMetadata v obs loc values).event i).thread == .initial) ==
    p.metadata.preexec.initialActions.any (fun x => x.id == actionId p.metadata.preexec i)) = true
  rw [hi]
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have hf : actionId p.body.metadata.preexec j ≠ ScalarParamInit.initId :=
      fun he => body_ids_fresh p (he ▸ actionId_mem p.body.metadata.preexec j)
    change (false == (([p.row.action] : List (Action σ)).any
      (fun x => x.id == actionId p.body.metadata.preexec j))) = true
    simp [ScalarParamInit.Row.action, ScalarParamInit.Row.entry, beq_eq_decide, Ne.symm hf]

theorem extract_decoded (p : Profile σ param input keys e) (v : σ) (obs : Inputs p) (s : Script)
    (hs : p.script v obs = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ loc, p.location obs = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (view : GenericExtraction.ExecutionView),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues (ids p.metadata.preexec).length ρ
        WitnessSmt.Represents ρ w ∧ p.Bounded v obs loc w values ∧
          GenericExtraction.extract p.metadata.preexec v ((p.decodedMetadata v obs loc values).candidate w)
            display = .ok (.execution view) := by
  obtain ⟨loc, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hr, hrep, hb⟩ := recover p v obs loc ρ hm
  let values := ScalarRfScript.decodeValues (ids p.metadata.preexec).length ρ
  let m := p.decodedMetadata v obs loc values
  obtain ⟨view, he⟩ := PreexecSmt.extract_of_passes m v (partition p v obs loc values) display _ hb.1
  exact ⟨loc, hl, hr, view, hrep, hb, he⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate
