module

import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
import Silmaril.Semantics.FunctionBag.Atomic.Thms

/-! Exercise the atomic projection on the retained SQLite `validJulianDay` bag. -/

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag

open Silmaril.Semantics.FunctionBag

private def leafMember (slot : Nat) : {f // f ∈ (leafShape slot).members} :=
  ⟨leaf, List.mem_singleton_self _⟩

theorem atomic_leaf (slot : Nat) :
    ((assembly slot).singleton (leafMember slot)).singletonBody = object ∧
    ((registerIR slot).singleton (leafMember slot)).singletonBody = candidate ∧
    ((leafShape slot).singleton leaf).exports = [leafExport slot] ∧
    ((leafShape slot).singleton leaf).imports = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem atomic_leaf_cut (slot : Nat) :
    (leafShape slot).wiring.recompose (fun f => (leafShape slot).singleton f.val) = leafShape slot :=
  Shape.recompose_singletons (leaf_shape_valid slot)

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag
