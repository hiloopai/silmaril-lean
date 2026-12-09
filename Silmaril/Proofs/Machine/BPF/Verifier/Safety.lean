module

public import Silmaril.Machine.BPF.Verifier.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Verifier
open Silmaril.Machine.BPF.Verifier

universe u v
variable {S : Type u} {A : Type v} [DecidableEq A] {sys : System S}
    {covers : A → S → Prop} {entry : A} {transfer : Transfer A} {cert : List A}

private theorem closed (accepted : checkCert entry transfer cert = true) :
    entry ∈ cert ∧ ∀ a ∈ cert, ∃ bs, transfer a = some bs ∧ ∀ b ∈ bs, b ∈ cert := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  refine ⟨accepted.1, fun a ha => ?_⟩
  have checked := accepted.2 a ha
  cases h : transfer a with
  | none => simp [closedAt, h] at checked
  | some bs =>
    simp only [closedAt, h, List.all_eq_true, decide_eq_true_eq] at checked
    exact ⟨bs, rfl, checked⟩

theorem checkCert_sound (model : Models sys covers entry transfer)
    (accepted : checkCert entry transfer cert = true) : Safe sys := by
  obtain ⟨first, edges⟩ := closed accepted
  let inv := fun s => ∃ a ∈ cert, covers a s
  have preserve : ∀ s, inv s → sys.good s ∧ ∀ t, sys.step s t → inv t := by
    rintro s ⟨a, ha, hs⟩
    obtain ⟨bs, ok, inside⟩ := edges a ha
    obtain ⟨good, forward⟩ := model.localStep a s bs hs ok
    refine ⟨good, fun t step => ?_⟩
    obtain ⟨b, hb, ht⟩ := forward t step
    exact ⟨b, inside b hb, ht⟩
  intro s reach
  have covered : inv s := by
    induction reach with
    | start h => exact ⟨entry, first, model.start _ h⟩
    | next _ step ih => exact (preserve _ ih).2 _ step
  exact (preserve _ covered).1

theorem ranked_sound (model : Models sys covers entry transfer) {rank : A → Nat}
    (accepted : checkCert entry (ranked rank transfer) cert = true) :
    Safe sys ∧ Terminates sys := by
  have restricted : Models sys covers entry (ranked rank transfer) :=
    ⟨model.start, fun a s bs hs ok =>
      model.localStep a s bs hs (Option.eq_some_of_filter_eq_some ok)⟩
  refine ⟨checkCert_sound restricted accepted, ?_⟩
  obtain ⟨first, edges⟩ := closed accepted
  have accessible : ∀ n a, rank a = n → a ∈ cert → ∀ s, covers a s →
      Acc (fun t s => sys.step s t) s := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a hn ha s hs
      refine .intro s fun t step => ?_
      obtain ⟨bs, ok, inside⟩ := edges a ha
      obtain ⟨b, hb, ht⟩ := (restricted.localStep a s bs hs ok).2 t step
      simp only [ranked, Option.filter_eq_some_iff, List.all_eq_true, decide_eq_true_eq] at ok
      exact ih (rank b) (hn ▸ ok.2 b hb) b rfl (inside b hb) t ht
  exact fun s hs => accessible _ entry rfl first s (model.start s hs)

end Silmaril.Proofs.Machine.BPF.Verifier
