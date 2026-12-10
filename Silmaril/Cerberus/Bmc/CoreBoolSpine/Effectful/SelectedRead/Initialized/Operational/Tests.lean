module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Thms
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Tests

open Core Core.Dynamics Core.MemoryTrace GlobalScalarInit Silmaril.Logic.Smt
open Mem.Concrete.InitializedInt (allocate store)

-- Distinct spellings of the same pointer key, with annotated pure operands.
private def p : Profile Unit where
  binder := ⟨⟨[]⟩, 6, .id "arg"⟩
  ptr := ⟨⟨[]⟩, 6, .none⟩
  flag := ⟨⟨[]⟩, 7, .none⟩
  same := rfl
  distinct := by decide
  input := ⟨17, ⟨48⟩, 4, 4, -3, by decide, by decide⟩
  target := ⟨4, by decide, -2147483648, 2147483647, by decide⟩
  width := rfl
  bounded := by decide
  loc := .unknown
  payload := ()
  guardAnn := [.loc .unknown]
  ptrAnn := [.loc .unknown]

private def before : Mem.Concrete.State := {nextId := 17, lastAddress := 52}

-- Construct the entry slot with the actual typed allocator and store.
-- These are setup operations outside the conditional's memory trace.
private theorem initialized (file : Program) : ∃ m, Slot p m := by
  let tags : Mem.Concrete.Tags := ⟨file.tagDefs, before.enumTypes⟩
  obtain ⟨allocated, _, aligned, live⟩ :=
    allocate tags [] before (by decide) (by decide)
  obtain ⟨written, _, held⟩ :=
    store tags [] allocated _ _ (-3) aligned live (by unfold Mem.Concrete.IntRange; decide)
  exact ⟨written, held⟩

example (file : Program) (labels : Labels) :
    ∃ e m ρ, TypedBranch.erase 3 p.source.expr = some e ∧ Slot p m ∧ p.atInput (-3) true ρ ∧
      (∃ hr : @WitnessSmt.InRange 2 ρ, (WitnessSmt.decode ρ hr).rf 1 = 0) ∧
      Run file labels ⟨.effectExpr e (p.env true), [], m⟩ ["Load"]
        ⟨.value (.loaded (.specified (.integer (-3)))), [.annotations [⟨none, [], false, 48, 4⟩]],
          {m with lastUsed := some 17}⟩ := by
  obtain ⟨m, slot⟩ := initialized file
  obtain ⟨_, ρ, hm, _, hr, _, out, run⟩ := Operational.active_witness p file labels m slot rfl
  exact ⟨erased p, m, ρ, erase_eq p, slot, hm, ⟨hr, (out.selected rfl).1⟩, run⟩

-- An unrelated observation is allowed off-path, even before allocation.
example (file : Program) (labels : Labels) :
    ∃ ρ, p.atInput 99 false ρ ∧
      Run file labels ⟨.effectExpr (erased p) (p.env false), [], before⟩ []
        ⟨.value (.loaded (.unspecified intTy)), [], before⟩ := by
  obtain ⟨ρ, hm, _⟩ := witness p 99 false (by simp)
  exact ⟨ρ, hm, (agreement p file labels before hm (by simp)).2⟩

-- Any true model must agree with the concrete negative integer.
example (file : Program) (labels : Labels) (m : Mem.Concrete.State) (slot : Slot p m)
    (z : Int) (ρ : Model) (hm : p.atInput z true ρ) :
    z = -3 ∧ Run file labels (entry p true m) ["Load"] (result p true z m) := by
  obtain ⟨⟨_, out⟩, run⟩ := agreement p file labels m hm (fun _ => slot)
  exact ⟨(out.selected rfl).2, run⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Tests
