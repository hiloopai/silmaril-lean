module

public import Silmaril.ProofFormats.ProblemRepresentation.Defs

public section

namespace Silmaril.Proofs.ProofFormats.ProblemRepresentation

open Silmaril.Formats (PER)
open Silmaril.ProofFormats.ProblemRepresentation

universe u

variable {Raw Intermediate Core : Type} {M : Type u}

theorem checkEquivalent_iff [DecidableEq Core] (decode : Raw → Option Core) (a b : Raw) :
    checkEquivalent decode a b = true ↔ (PER.ofDecoder decode).rel a b := by
  cases ha : decode a <;> cases hb : decode b <;>
    simp [checkEquivalent, PER.ofDecoder, ha, hb, eq_comm (a := _)]

theorem decodePull_comp (R : PER Core) (outer : Raw → Option Intermediate)
    (inner : Intermediate → Option Core) (a b : Raw) :
    (R.decodePull (fun x => (outer x).bind inner)).rel a b ↔
      ((R.decodePull inner).decodePull outer).rel a b := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨a', ha, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨b', hb, hy⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨a', b', ha, hb, x, y, hx, hy, h⟩
  · rintro ⟨a', b', ha, hb, x, y, hx, hy, h⟩
    exact ⟨x, y, Option.bind_eq_some_iff.mpr ⟨a', ha, hx⟩,
      Option.bind_eq_some_iff.mpr ⟨b', hb, hy⟩, h⟩

theorem modelPER_decode_dom (holds : Core → M → Prop) (decode : Raw → Option Core) (a : Raw) :
    ((modelPER holds).decodePull decode).Dom a ↔ ∃ x, decode a = some x := by
  constructor
  · rintro ⟨x, _, hx, _, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, x, hx, hx, fun _ => Iff.rfl⟩

end Silmaril.Proofs.ProofFormats.ProblemRepresentation
