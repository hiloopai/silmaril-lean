module

public import Silmaril.Logic.Lem.Reconstruction.Thms
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Scheduling.Thms

/-! # A parsed continuation retains the entire erased prefix -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Elaboration

theorem after {t ss more} {d : Standard.Linked t ss} {next : Standard.Linked t (ss ++ more)}
    (ok : Standard.linkAfter d more = .ok next) :
    ∃ fs, parseSources more = .ok fs ∧
      ∃ (b : Batch d.development.exports d.development.world) (hb : b.Typed d.prepared.rules.target fs)
        (parsed : parseSources (ss ++ more) = .ok (d.source.inputs ++ fs)),
        Scheduling.Schedule (d.development.exports.map Prod.fst) fs b.order ∧
        next = ⟨d.prepared, _, parsed, ((eraseBuild d.development).append b).recover
          (Batch.typed_append _ b (build_typed d.development) hb)⟩ := by
  unfold Standard.linkAfter at ok
  split at ok
  · cases ok
  · rename_i fs parsed
    cases h : Elaboration.linkAfter d.prepared.hooks d.development fs with
    | error err => rw [h] at ok; cases ok
    | ok result =>
      obtain ⟨b, rfl⟩ := Development.linkAfter_append h
      rw [h] at ok
      cases Except.ok.inj ok
      have joined : parseSources (ss ++ more) = .ok (d.source.inputs ++ fs) := by
        unfold parseSources
        simp only [List.mapM_append, ← parseSources.eq_1, d.source.parsed, parsed]
        rfl
      obtain ⟨order, sched⟩ := Scheduling.schedule_iff.mpr
        (Scheduling.ordered_permutation_iff.mp ⟨_, b.ordered⟩)
      have eq : b.order = order := List.append_cancel_left (sched.after_order h)
      rw [← eq] at sched
      refine ⟨fs, parsed, eraseBuild b, build_typed b, joined, sched, ?_⟩
      apply congrArg (fun z => Standard.Linked.mk d.prepared ⟨_, joined, z⟩)
      apply eraseBuild_injective
      rw [Batch.erase_recover, eraseBuild_append]
      rfl

end Silmaril.Logic.Lem.Reconstruction.Proofs
