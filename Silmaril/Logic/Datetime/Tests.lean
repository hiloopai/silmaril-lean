module

import Silmaril.Logic.Datetime.Thms

namespace Silmaril.Logic.Datetime.Tests

open CategoryTheory

private def disabled : Signature := ⟨false, ∅⟩
private def unnamed : Signature := ⟨true, ∅⟩
private def named : Signature := ⟨true, {"UTC"}⟩

private def noZones : Model disabled Int Int Int := ⟨fun h => nomatch h⟩

private def addKey : unnamed ⟶ named := ⟨id, fun _ h => False.elim h⟩

private def rulesForOffset (offset : Int) : ZoneSemantics Int Int :=
  ⟨Set.univ, fun instant => some (instant + offset), Set.univ, fun _ => trivial⟩

private def unavailable : ZoneSemantics Int Int :=
  ⟨∅, fun _ => none, ∅, fun h => nomatch h⟩

private def utcOnly : Model unnamed Int Int Int := ⟨fun _ zone =>
  match zone with
  | .utc => rulesForOffset 0
  | .fixed _ => unavailable
  | .named key => False.elim key.property⟩

-- A bounded fixture with a fold at wall 0, incomplete information at wall 1,
-- and a complete empty fiber at wall 2.
private def boundedRules : ZoneSemantics Int Int where
  instantCovered := {instant | instant = 0 ∨ instant = 1 ∨ instant = 2}
  localAt := fun instant => if instant = 0 ∨ instant = 1 then some 0 else none
  localComplete := {wall | wall = 0 ∨ wall = 2}
  covered_of_localAt := by
    intro instant wall h
    split at h
    · exact ‹instant = 0 ∨ instant = 1›.imp_right Or.inl
    · contradiction

private def withFixedAndNamed : Model named Int Int Int := ⟨fun _ zone =>
  match zone with
  | .utc => rulesForOffset 0
  | .fixed offset => rulesForOffset offset
  | .named _ => boundedRules⟩

private def installedUTC : ZoneRef named Int := .named ⟨"UTC", rfl⟩

private def utcReads : Sentence unnamed Int Int Int :=
  .atom ⟨rfl, .utc, .localAtEq 5 (some 5)⟩

example : (room Int Int Int disabled).Sat (Discrete.mk noZones) .truth := trivial

example : (room Int Int Int unnamed).Sat (Discrete.mk utcOnly) utcReads := rfl

example : (room Int Int Int unnamed).Sat (Discrete.mk utcOnly)
    (.atom ⟨rfl, .fixed 3600, .localAtEq 5 none⟩) := rfl

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    ((corridor Int Int Int addKey).sen
      (.conj utcReads (.atom ⟨rfl, .fixed 3600, .localAtEq 5 (some 3605)⟩))) :=
  (satisfaction addKey withFixedAndNamed _).mpr ⟨rfl, rfl⟩

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    (.conj (.atom ⟨rfl, .utc, .localAtEq 5 (some 5)⟩)
      (.atom ⟨rfl, installedUTC, .localAtEq 5 none⟩)) := ⟨rfl, rfl⟩

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    (.conj (.atom ⟨rfl, installedUTC, .instantCovered 2⟩)
      (.atom ⟨rfl, installedUTC, .localAtEq 2 none⟩)) := ⟨Or.inr (Or.inr rfl), rfl⟩

private theorem foldCandidates : boundedRules.candidates 0 = ({0, 1} : Set Int) := by
  ext instant
  change (if instant = 0 ∨ instant = 1 then some 0 else none) = some (0 : Int) ↔
    instant ∈ ({0, 1} : Set Int)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by simp) ‹_›

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    (.conj (.atom ⟨rfl, installedUTC, .candidatesEq 0 {0, 1}⟩)
      (.neg (.atom ⟨rfl, installedUTC, .mustResolve 0 {0}⟩))) := by
  refine ⟨foldCandidates, fun h => ?_⟩
  have h' := h.2 (show (1 : Int) ∈ boundedRules.candidates 0 by rw [foldCandidates]; simp)
  exact (by decide : (1 : Int) ≠ 0) h'

private theorem emptyFiber (wall : Int) (h : wall ≠ 0) : boundedRules.candidates wall = ∅ := by
  ext instant
  change (if instant = 0 ∨ instant = 1 then some 0 else none) = some wall ↔ False
  split <;> simp_all [Ne.symm h]

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    (.conj (.neg (.atom ⟨rfl, installedUTC, .localComplete 1⟩))
      (.conj (.atom ⟨rfl, installedUTC, .candidatesEq 1 ∅⟩)
        (.neg (.atom ⟨rfl, installedUTC, .mustResolve 1 Set.univ⟩)))) := by
  have h := emptyFiber 1 (by decide)
  refine ⟨?_, h, boundedRules.not_mustResolve_of_empty 1 Set.univ h⟩
  change ¬ ((1 : Int) = 0 ∨ (1 : Int) = 2)
  decide

example : (room Int Int Int named).Sat (Discrete.mk withFixedAndNamed)
    (.conj (.atom ⟨rfl, installedUTC, .localComplete 2⟩)
      (.atom ⟨rfl, installedUTC, .candidatesEq 2 ∅⟩)) :=
  ⟨Or.inr rfl, emptyFiber 2 (by decide)⟩

end Silmaril.Logic.Datetime.Tests
