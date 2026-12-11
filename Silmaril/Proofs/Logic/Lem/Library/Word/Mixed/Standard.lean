module

public import Silmaril.Logic.Lem.Library.Word.Mixed.Standard.Defs
import all Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
open Shallow Elaboration

private def declares (t : Surface.Target) (e : Symbol) : Job → Bool
  | .install sc ⟨_, .spec x none _⟩ pub =>
    decide (pub = e.publication ∧ find? t (sc.key x.val) = some e)
  | _ => false

private def tested {t fs} (p : Standard.Prepared t) (d : DevelopmentWith p.rules p.types fs) :=
  [false, true].all fun sign =>
    d.files.jobs.any (declares t (external sign)) && [false, true].all fun wide =>
      (Shallow.value? d ["Client", name wide sign] (scheme wide)).isSome

set_option maxRecDepth 60000 in
private theorem checkFiles (b : Backend) :
    (Standard.linkFiles b.target client.val (profile := options b.target)).map
      (fun a => tested a.fst a.snd) = .ok true := by
  cases b <;> lem_rfl

private theorem installed {t} (d : Standard.Linked t sources)
    (h : Standard.wordProfile d.prepared.size = selected.profile)
    (checked : tested d.prepared d.development = true) : Installed d := by
  intro sign
  have bool_mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  obtain ⟨jobs, vals⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked sign (bool_mem sign))
  refine ⟨?_, fun wide => List.all_eq_true.mp vals wide (bool_mem wide)⟩
  obtain ⟨j, hj, hs⟩ := List.any_eq_true.mp jobs
  unfold declares at hs
  split at hs
  · obtain ⟨rfl, key⟩ := of_decide_eq_true hs
    rw [← h]
    exact (d.word hj key).2
  · cases hs

theorem standard (b : Backend) :
    ∃ d : Standard.Linked b.target sources,
      Standard.linkSources b.target sources (profile := options b.target) = .ok d ∧ Installed d := by
  have checked := checkFiles b
  cases eq : Standard.linkFiles b.target client.val (profile := options b.target) with
  | error => rw [eq] at checked; cases checked
  | ok v =>
    obtain ⟨p, a⟩ := v
    let d : Standard.Linked b.target sources := ⟨p, client.val, client.property, a⟩
    have hp := Configuration.prepare_selection (Standard.linkFiles_prepared eq)
    have h : Standard.wordProfile p.size = selected.profile := by rw [hp]; rfl
    refine ⟨d, ?_, installed d h ?_⟩
    · unfold Standard.linkSources
      split
      · rename_i _ he; cases he.symm.trans client.property
      · rename_i _ he; cases Except.ok.inj (he.symm.trans client.property)
        rw [eq]; rfl
    · rw [eq] at checked
      exact Except.ok.inj checked

end Silmaril.Logic.Lem.Library.Word.Mixed.Proofs
