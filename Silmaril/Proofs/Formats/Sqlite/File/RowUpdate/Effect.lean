module

public import Silmaril.Formats.Sqlite.File.RowUpdate.Defs
import Silmaril.Formats.Sqlite.File.PagePatch.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.File.RowUpdate

open Silmaril.Formats Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.RowUpdate

theorem effect {image : Image} {edits : List PagePatch} {out : Bytes}
    (h : Physical.apply? image edits = some out) :
    out.length = image.source.length ∧ ∀ i : Nat,
      (∀ p ∈ edits, ¬ (p.start image.header.pageSize ≤ i ∧
        i < p.start image.header.pageSize + p.expected.length)) →
      out.data[i]? = image.source.data[i]? := by
  induction edits generalizing image with
  | nil =>
    simp only [Physical.apply?, Option.some.injEq] at h
    subst out
    simp
  | cons p ps ih =>
    simp only [Physical.apply?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, first, rest⟩ := h
    obtain ⟨length, byte⟩ := ih rest
    have step := PagePatch.apply?_effect first
    refine ⟨length.trans step.length, fun i outside => ?_⟩
    rw [byte i (fun q hq => outside q (List.mem_cons_of_mem _ hq))]
    exact (step.byte i).trans (ite_eq_right (outside p List.mem_cons_self))

theorem apply?_effect {plan : Plan} {current out : Bytes}
    (h : plan.apply? current = some out) :
    current = plan.image.source ∧ out.length = current.length ∧ ∀ i : Nat,
      (∀ p ∈ plan.edits, ¬ (p.start plan.image.header.pageSize ≤ i ∧
        i < p.start plan.image.header.pageSize + p.expected.length)) →
      out.data[i]? = current.data[i]? := by
  unfold Plan.apply? at h
  split at h
  next eq => subst current; exact ⟨rfl, effect h⟩
  next => cases h

end Silmaril.Proofs.Formats.Sqlite.File.RowUpdate
