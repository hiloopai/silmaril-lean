module

public import Silmaril.Science.Geodesy.H3.Defs
import Silmaril.Proofs.Science.Geodesy.H3.Parent

public section

namespace Silmaril.Science.Geodesy.H3

theorem isValidCell_eq_true (word : Index) : isValidCell word = true ↔ word.Valid :=
  Iff.of_eq decide_eq_true_eq

theorem Index.resolution_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).resolution = target :=
  Proofs.Science.Geodesy.H3.resolution_atResolution word target

theorem Index.baseCell_atResolution (word : Index) (target : BitVec 4) :
    (word.atResolution target).baseCell = word.baseCell :=
  Proofs.Science.Geodesy.H3.baseCell_atResolution word target

theorem Index.digit_atResolution (word : Index) (target : BitVec 4) (i : Fin 15) :
    (word.atResolution target).digit i =
      if i.val < target.toNat then word.digit i else 7 :=
  Proofs.Science.Geodesy.H3.digit_atResolution word target i

/-- Truncating to a coarser or equal resolution preserves cell validity. -/
theorem Index.valid_atResolution {word : Index} (hw : word.Valid) {target : BitVec 4}
    (ht : target.toNat ≤ word.resolution.toNat) : (word.atResolution target).Valid :=
  Proofs.Science.Geodesy.H3.valid_atResolution hw ht

theorem Index.atResolution_self {word : Index} (hw : word.Valid) :
    word.atResolution word.resolution = word :=
  Proofs.Science.Geodesy.H3.atResolution_self hw

/-- Truncation through an intermediate resolution gives the same packed word. -/
theorem Index.atResolution_atResolution (word : Index) {middle target : BitVec 4}
    (ht : target.toNat ≤ middle.toNat) :
    (word.atResolution middle).atResolution target = word.atResolution target :=
  Proofs.Science.Geodesy.H3.atResolution_atResolution word ht

theorem cellToParent_eq_ok {word : Index} (hw : word.Valid) {target : Int}
    (h₀ : 0 ≤ target) (ht : target.toNat ≤ word.resolution.toNat) :
    cellToParent word target = .ok (word.atResolution (BitVec.ofNat 4 target.toNat)) :=
  Proofs.Science.Geodesy.H3.cellToParent_eq_ok hw h₀ ht

/-- A successful parent is valid and preserves the base and the active prefix. -/
theorem cellToParent_spec {word parent : Index} {target : Int}
    (h : cellToParent word target = .ok parent) :
    word.Valid ∧ parent.Valid ∧ parent.resolution.toNat = target.toNat ∧
      parent.baseCell = word.baseCell ∧
      ∀ i : Fin 15, parent.digit i = if i.val < target.toNat then word.digit i else 7 :=
  Proofs.Science.Geodesy.H3.cellToParent_spec h

end Silmaril.Science.Geodesy.H3
