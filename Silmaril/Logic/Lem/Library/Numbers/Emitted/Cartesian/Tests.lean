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
  exact ⟨m,fun c _ => ⟨h c.read,(c.read.iff (h c.read)).mpr c.observed⟩,refuted (h wrong)⟩

run_elab do
  for n in [``resolve?, ``Code.value, ``Resolved.iff, ``Resolved.source_iff, ``models,
      ``widen_iff, ``narrow_iff, ``shared_sources, ``joint, ``Slots.slot_iff, ``Slots.iff,
      ``Slots.source_iff, ``Slots.shared_sources, ``Slots.joint] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian
