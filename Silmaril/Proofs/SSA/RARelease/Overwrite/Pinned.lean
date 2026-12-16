module

public import Silmaril.SSA.RARelease.Overwrite.Defs
import Silmaril.Proofs.SSA.RARelease.Replay

/-! Pinned exact outcomes distinguish all finite lists of releases. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open Nom RADKL RARelease.Proofs

variable {n : ℕ} {V X : Type} [Nominal ℕ V] [Nominal ℕ X]
  {h : RA.WStore ℕ V} {p q : List (Fin n × V)} {x y : X}

theorem common {o} (a : (raW ℕ V).ExitsTo (emit x p) h o) (b : (raW ℕ V).ExitsTo (emit y q) h o) :
    p = q ∧ x = y := by
  obtain ⟨_, _, _, r, rfl⟩ := a
  obtain ⟨_, _, _, s, eq⟩ := b
  obtain ⟨rfl, rfl, es, pe, batch⟩ := collect r
  obtain ⟨rfl, rfl, fs, qf, batch'⟩ := collect s
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq).1
  rw [Batch.unique batch batch' (fun _ _ => rfl)] at pe
  exact ⟨pe.symm.trans qf, rfl⟩

theorem exact_iff (ok : h ∈ compatible n V) :
    (raW ℕ V).RefAt (emit x p) (emit y q) h ↔ p = q ∧ x = y := by
  obtain ⟨_, _, _, rep⟩ := ok
  have pre := owns rep
  constructor
  · intro ref
    obtain ⟨es, l, eq, batch⟩ := can_emit pre p
    have a : (raW ℕ V).ExitsTo (emit x p) h (Res.mk ∅ (x, l)) :=
      ⟨∅, x, l, eq ▸ perform batch x, rfl⟩
    exact common a ((ref.resolve_left (safe_emit pre y q).1).2.1 _ a)
  · rintro ⟨rfl, rfl⟩
    exact .inr ⟨(safe_emit pre _ _).1, fun _ a => a, id⟩

theorem framed_iff {pre : Set (RA.WStore ℕ V)} (ok : ∃ h ∈ pre, h ∈ compatible n V) :
    (raW ℕ V).Refines (emit x p) (emit y q) pre ↔ p = q ∧ x = y := by
  constructor
  · obtain ⟨h, hp, rh⟩ := ok
    exact fun ref => (exact_iff rh).mp (ref h hp _ _ (SepAlg.join_emp h))
  · rintro ⟨rfl, rfl⟩
    exact Machine.Refines.refl _ _

end SSA.RARelease.Overwrite.Proofs
