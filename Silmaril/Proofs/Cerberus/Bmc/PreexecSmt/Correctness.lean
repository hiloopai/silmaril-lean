module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
public import Silmaril.Cerberus.Bmc.Cat.Thms
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Proofs

open Cat ConcreteRC11 Preexec PreexecCat WitnessSmt

variable {σ : Type} {p : Preexecution σ}

theorem env_eq (m : Metadata p) (v : σ) (w : Choices (ids p).length) (display : Bool) :
    (m.fixed v).env w = { (m.candidate w).envForRC11 p v display with visible := fun _ => false } := by
  have hrel : ((m.fixed v).env w).rel = ((m.candidate w).envForRC11 p v display).rel := by
    funext r a b
    cases r <;> rfl
  exact congrArg (fun rel => Env.mk ((m.fixed v).env w).active (fun _ => false)
    ((m.fixed v).env w).set rel) hrel

theorem evalChecks_eq (m : Metadata p) (v : σ) (w : Choices (ids p).length) (display : Bool) :
    RC11.program.evalChecks ((m.fixed v).env w) =
      RC11.program.evalChecks ((m.candidate w).envForRC11 p v display) := by
  rw [env_eq m v w display, Program.evalChecks_visible]

theorem pinned_run_total {n : Nat} (η : Env n) : ∃ r, RC11.program.run η = .ok r := by
  -- Only the static name-resolution branches matter for the result tag.
  -- This reduces even when the environment and carrier size are unknown.
  have h : (RC11.program.run η).toOption.isSome = true := rfl
  cases hh : RC11.program.run η with
  | error e => simp [hh, Except.toOption] at h
  | ok r => exact ⟨r, rfl⟩

private theorem base_eq (m : Metadata p) (v : σ) (hp : m.checkPartition = true)
    (w : Choices (ids p).length) :
    ((m.fixed v).witness w).check (m.fixed v).active (m.fixed v).initial =
      BaseWitness.checkPreexec p v (m.candidate w).witness := by
  have flags : (m.fixed v).initial = (fun a => p.initialActions.any fun i => i.id == actionId p a) := by
    funext a
    exact beq_iff_eq.mp (List.all_eq_true.mp hp a (mem_vertices a))
  rw [flags]
  rfl

theorem passes_iff (m : Metadata p) (v : σ) (hp : m.checkPartition = true)
    (w : Choices (ids p).length) (display : Bool) :
    Passes (m.fixed v) w ↔ ∃ r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true := by
  have hp' : (m.candidate w).checkPartition p = true := hp
  constructor
  · rintro ⟨hw, bs, hc, hall⟩
    rw [base_eq m v hp w] at hw
    obtain ⟨r, hr⟩ := pinned_run_total ((m.candidate w).envForRC11 p v display)
    refine ⟨r, ?_, ?_⟩
    · rw [ConcreteRC11.run_of_checks _ _ _ _ hp' hw, hr]
      rfl
    · rw [evalChecks_eq m v w display, Program.run_checks _ _ r hr] at hc
      cases hc
      simpa [Report.consistent, List.all_map, Function.comp_def] using hall
  · rintro ⟨r, hr, hc⟩
    have hw : BaseWitness.checkPreexec p v (m.candidate w).witness = true := by
      cases he : BaseWitness.checkPreexec p v (m.candidate w).witness
      · simp [ConcreteRC11.run, ConcreteRC11.runWith, hp', he] at hr
        change Except.ok Result.witnessRejected = .ok (.checked r) at hr
        cases hr
      · rfl
    rw [ConcreteRC11.run_of_checks _ _ _ _ hp' hw] at hr
    have hr' : RC11.program.run ((m.candidate w).envForRC11 p v display) = .ok r := by
      cases he : RC11.program.run ((m.candidate w).envForRC11 p v display) <;>
        simp_all [Except.map, Functor.map]
    refine ⟨(base_eq m v hp w).trans hw, r.checks.map Prod.snd, ?_, ?_⟩
    · rw [evalChecks_eq m v w display]
      exact Program.run_checks _ _ r hr'
    · simpa [Report.consistent, List.all_map, Function.comp_def] using hc

theorem sat_iff (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool) :
    (m.script v).Sat ↔ ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true := by
  rw [Metadata.script, WitnessSmt.script_sat_iff]
  exact exists_congr fun w => passes_iff m v hp w display

theorem extract_of_passes (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    (w : Choices (ids p).length) (h : Passes (m.fixed v) w) :
    ∃ view, GenericExtraction.extract p v (m.candidate w) display = .ok (.execution view) := by
  obtain ⟨r, hrun, hcons⟩ := (passes_iff m v hp w display).mp h
  simp [GenericExtraction.extract, GenericExtraction.extractWith, hrun, hcons, Bind.bind, Except.bind]
  exact ⟨_, rfl⟩

theorem extract_decoded (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Silmaril.Logic.Smt.Model} (hm : (m.script v).Holds ρ) :
    ∃ (hr : @WitnessSmt.InRange (ids p).length ρ) (view : GenericExtraction.ExecutionView),
      Represents ρ (decode ρ hr) ∧
      GenericExtraction.extract p v (m.candidate (decode ρ hr)) display = .ok (.execution view) := by
  obtain ⟨hr, hrep, hpasses⟩ := WitnessSmt.decode_of_holds hm
  obtain ⟨view, he⟩ := extract_of_passes m v hp display (decode ρ hr) hpasses
  exact ⟨hr, view, hrep, he⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.Proofs
