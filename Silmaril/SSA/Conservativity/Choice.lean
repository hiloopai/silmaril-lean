module

public import Silmaril.SSA.Conservativity.Defs
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms

/-!
# A signature for the conservativity test

Neel Krishnaswami's *ssa-v2*, `lean/SSA/Std/{Model,Specs,Thr,Eff}.lean`,
supplies the scheduler, its specification, thread formulas and the effect
algebra. We restrict the actions to the scheduler and introduce one pure
instruction of type `1 → 1 + 1`. No equation for that instruction is in λ_lab.
-/

@[expose] public section

namespace SSA.Conservativity.Choice

open Ref Nom SepAlg

/-- A bit supplied by a pure instruction and an independent scheduler choice. -/
@[reducible] def sig : Sig where
  Base := Std.SBase
  POp := Unit
  EOp := Unit
  psrc _ := .unit
  ptrg _ := .sum .unit .unit
  esrc _ := .unit
  etrg _ := .sum .unit .unit

/-- In this model the pure instruction returns left. -/
@[reducible] noncomputable def model : Model ℕ sig (Heap ℕ) where
  base := Std.base ℕ
  pop _ _ := Sum.inl PUnit.unit
  pop_smul _ _ _ := rfl
  mach := ⟨fun _ w => (Std.mach ℕ).step ⟨.ch, PUnit.unit⟩ w⟩
  sched :=
    { ch := ⟨(), PUnit.unit⟩
      l := Sum.inl PUnit.unit
      r := Sum.inr PUnit.unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName := id
  ofName_smul _ _ := rfl

/-- The standard thread formulas and name types. -/
@[reducible] noncomputable def threads : ThrModel model where
  Fml := (Std.thr ℕ).Fml
  sem := (Std.thr ℕ).sem
  sem_smul := (Std.thr ℕ).sem_smul
  lvl := (Std.thr ℕ).lvl
  lvl_smul := (Std.thr ℕ).lvl_smul
  tid := .tid
  tidN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := .lck
  lckN := ⟨id, id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Every triple is {emp} choice {emp}. Neither freshness nor any axiom is assumed. -/
def specs : Specs model where
  sp _ :=
    { G := .unit
      pre _ _ := {emp}
      post _ _ _ := {emp}
      pre_smul := (Std.chSpec (𝔸 := ℕ)).pre_smul
      post_smul := (Std.chSpec (𝔸 := ℕ)).post_smul }
  fresh _ := False
  ax _ _ _ _ := False

/-- The empty set of region axioms in the threaded syntax. -/
def noAx : CAx threads := fun _ _ _ _ => False

/-- The two jumps are closed, pure and have a single exit. -/
def computed : Reg sig [] (.arr (.sum .unit .unit)) := .app .stoup (.pop () .unit)

/-- The jump carrying a literal left injection. -/
def literal : Reg sig [] (.arr (.sum .unit .unit)) := .app .stoup (.inl .unit)

/-- Precisely the rules used by the witness. -/
def jumpRules (c : CRule) : Prop := c = .stoup ∨ c = .app ∨ c = .rewrite

end SSA.Conservativity.Choice
