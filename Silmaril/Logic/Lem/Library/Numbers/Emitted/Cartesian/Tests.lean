module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Models
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
import all Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs
import all Init.Data.Repr
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Models
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
open Standard.VerifiedTargets.Emitted
open scoped Shallow

private def narrowZero : Fields :=
  ["hol","claim","lem_numAuxiliary","int32_from_int_64_0","bool",
    "app","app","const","min","=","arr","word32","arr","word32","bool",
    "app","const","words","sw2sw","arr","word64","word32",
    "app","const","words","n2w","arr","nat","word64","const","num","0","nat",
    "app","const","words","n2w","arr","nat","word32","const","num","0","nat"]

private def claim : Certified := ⟨narrowZero, by lem_rfl, by lem_rfl⟩

example : ∃ m, Satisfied [claim] m := joint [claim]

-- Preserve any interpretation of an unrelated signature.
example (rows : List Certified) (m : Meaning standard)
    (P : HOL4.Signature (HOL4.FromLem.Word.ops scalarHeads))
    (separate : ∀ q s, (signature scalar).lookup q = some s → P.lookup q ≠ some s) :
    ∃ n, (kernel n).restrict P = (kernel m).restrict P ∧ Satisfied rows n := by
  apply (extend_joint_iff rows m P).mpr
  intro c _ r h vis
  exact (separate _ _ (c.read.imports r h).visible vis).elim

-- Check that these are exactly the eight ordinary functions selected
-- by the kernel reader, and the two substituted casts.
private def found (x : Input) : Prop :=
  (Arithmetic.table false).find ((Arithmetic.table false).name x.1) x.1.type = some x.1

example : found power32 := by lem_rfl
example : found power64 := by lem_rfl
example : found abs32 := by lem_rfl
example : found abs64 := by lem_rfl
example : found (from32 true) := by lem_rfl
example : found (from32 false) := by lem_rfl
example : found (from64 true) := by lem_rfl
example : found (from64 false) := by lem_rfl
example : found widen := by lem_rfl
example : found narrow := by lem_rfl

-- Require the original signed cast and the ordered pair of index types.
example : principal? ⟨"words","sw2sw"⟩ =
    some ["min","fun","2","fcp","cart","2","min","bool","0","param","0",
          "fcp","cart","2","min","bool","0","param","1"] := by lem_rfl

#guard
  let ok := fun xs => (resolve? scalar (signature scalar) xs).isSome
  ok narrowZero && !ok (narrowZero.set 18 "w2w") && !ok (narrowZero.set 20 "word32") &&
    !(resolve? scalar (.empty _) narrowZero).isSome

-- A false, well-typed signed order comparison still resolves. In every
-- aligned model the lowered conclusion is refuted, including in the
-- model that satisfies all the true claims.
private def wrongOrder : Fields :=
  ["hol","claim","lem_numAuxiliary","wrongOrder","bool",
    "app","app","const","words","word_lt","arr","word32","arr","word32","bool",
    "app","const","words","n2w","arr","nat","word32","const","num","0","nat",
    "app","const","words","word_2comp","arr","word32","word32",
    "app","const","words","n2w","arr","nat","word32",
    "app","const","arithmetic","BIT1","arr","nat","nat","const","num","0","nat"]

private def wrong := (resolve? scalar (signature scalar) wrongOrder).get (by lem_rfl)

private theorem refuted {m} (h : wrong.agrees carriers m) :
    ¬(HOL4.kernelRoom _).Sat (.mk (kernel m)) wrong.sentence.lower := by
  have no : (Arithmetic.table false).truth? Arithmetic.model wrongOrder = some false := by lem_rfl
  intro yes; have e := (wrong.iff h).mp yes
  rw [no] at e; cases e

example (rows : List Certified) :
    ∃ m, Satisfied rows m ∧ ¬(HOL4.kernelRoom _).Sat (.mk (kernel m)) wrong.sentence.lower := by
  obtain ⟨m,h⟩ := models (S := signature scalar) carriers
  exact ⟨m,satisfied_iff.mpr (fun c _ => h c.read),refuted (h wrong)⟩

-- Isabelle prints the same name for narrowing and for reading a signed
-- integer. Keep these distinct even when both inputs and results are zero.
private def signedRows : List Fields :=
  [["isabelle","claim","Lem_numAuxiliary","int32_from_int_64_0","bool",
    "app","app","const","HOL","eq","arr","word32","arr","word32","bool",
    "app","const","Word","ring_1_class.signed","arr","word64","word32",
    "app","const","Int","ring_1_class.of_int","arr","int","word64","const","Groups","zero_class.zero","int",
    "app","const","Int","ring_1_class.of_int","arr","int","word32","const","Groups","zero_class.zero","int"],
   ["isabelle","claim","Lem_numAuxiliary","integer_from_int64_0","bool",
    "app","app","const","HOL","eq","arr","int","arr","int","bool",
    "app","const","Word","ring_1_class.signed","arr","word64","int",
    "app","const","Int","ring_1_class.of_int","arr","int","word64","const","Groups","zero_class.zero","int",
    "const","Groups","zero_class.zero","int"]]

private def signedUses := (Slots.used signedRows).instances.filter
  (fun r => (Arithmetic.table true).name r == ["Word","ring_1_class.signed"])

example : signedUses.map (·.type) = [FixedTypes.int64.arr FixedTypes.int32, FixedTypes.int64.arr Z] := by lem_rfl

example {r s} (hr : r ∈ signedUses) (hs : s ∈ signedUses) (hne : r.type ≠ s.type) :
    (Slots.used signedRows).slot r ≠ (Slots.used signedRows).slot s :=
  fun h => hne ((Slots.slot_iff (List.mem_filter.mp hr).1 (List.mem_filter.mp hs).1).mp h).2

run_elab do
  for n in [``resolve?, ``Code.value, ``Resolved.iff, ``Resolved.source_iff, ``models,
      ``abs32_iff, ``abs64_iff, ``power32_iff, ``power64_iff, ``from32_iff, ``from64_iff,
      ``widen_iff, ``narrow_iff, ``shared_sources, ``joint, ``extend_iff, ``extend_joint_iff, ``Slots.slot_iff, ``Slots.iff,
      ``Slots.source_iff, ``Slots.shared_sources, ``Slots.joint] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
