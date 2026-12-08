module

public import Silmaril.Machine.RegisterFragment.Thms
public import Silmaril.Machine.RegisterFragment.Join.Thms
public import Silmaril.Machine.RegisterFragment.Sim.Thms
public import Silmaril.Machine.RegisterFragment.Control.Thms

/-!
# Examples: register fragments, joins, simulations and addresses

Toy, ISA-neutral instances (two `Nat` registers), not models of any instruction set. They show
that each structure is inhabited non-trivially and pin the axioms of the main results.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment.Examples

open CategoryTheory

/-! ## Total fragments and a framed reindexing -/

/-- Two registers; `true` swaps them, `false` increments the first. -/
def pair : Frag Id :=
  Frag.ofTotal Bool (Nat × Nat) fun b p => if b then (p.2, p.1) else (p.1 + 1, p.2)

/-- The same instructions on three registers; the third is untouched. -/
def triple : Frag Id :=
  Frag.ofTotal Bool ((Nat × Nat) × Nat) fun b q => (pair.sem b q.1, q.2)

/-- `pair` framed into `triple`. -/
def pairToTriple : pair ⟶ triple := ⟨fun b => b, RegisterFrame.fst _ _, fun _ => rfl⟩

example : triple.sem true (((1, 2), 7) : (Nat × Nat) × Nat) = ((2, 1), 7) := rfl
example (b : Bool) (s : (Nat × Nat) × Nat) : (triple.sem b s).2 = s.2 := rfl

/-! ## Opcode-partial fragments and the adjunction -/

/-- Only the swap is supported. -/
def swapOnly : OpFrag Id :=
  ⟨Bool, Nat × Nat, fun b => if b then some (pair.sem true) else none⟩

/-- One instruction: swap. -/
def swap : Frag Id := Frag.ofTotal Unit (Nat × Nat) fun _ p => (p.2, p.1)

/-- Every opcode of `swap` has a matching definition in `swapOnly`. -/
def swapOnlyToSwap : swapOnly ⟶ Frag.toOp.obj swap where
  reindex _ := true
  frame := RegisterFrame.id _
  sem_le _ _ h := by cases h; rfl

/-- Its transpose under `support ⊣ toOp`: an arrow out of the supported opcodes. -/
def supportToSwap : OpFrag.support.obj swapOnly ⟶ swap :=
  ((OpFrag.supportAdjunction).homEquiv swapOnly swap).symm swapOnlyToSwap

example : (supportToSwap.reindex ()).1 = true := rfl

/-! ## Three kinds of failure, kept apart -/

/-- Division: UB on a zero divisor. -/
def divUB : Frag UB :=
  ⟨Unit, Nat × Nat, fun _ p => if p.2 = 0 then .ub else .ok (p.1 / p.2, p.2)⟩

/-- Decrement: no successor at zero. -/
def decOpt : Frag Option :=
  ⟨Unit, Nat, fun _ n => if n = 0 then none else some (n - 1)⟩

example : divUB.sem () ((4, 0) : Nat × Nat) = .ub := rfl
example : decOpt.sem () (0 : Nat) = none := rfl
example (R : Nat → Nat → Prop) : ¬ Relator.option.rel R (decOpt.sem () (0 : Nat)) (some 0) :=
  Relator.option_none_some R 0

/-! ## Joins -/

example : (FlatUB.ok 1 ⊔ FlatUB.ok 2 : FlatUB Nat) = FlatUB.ub := by decide
example : (FlatUB.undef ⊔ FlatUB.ok 2 : FlatUB Nat) = FlatUB.ok 2 := by decide
example : (FlatUB.ok 1 ⊓ FlatUB.ok 2 : FlatUB Nat) = FlatUB.undef := by decide
example : (FlatUB.ub ⊓ FlatUB.ok 2 : FlatUB Nat) = FlatUB.ok 2 := by decide

/-! ## Addresses -/

/-- Branch to `100` on zero, fall through to `4` otherwise. -/
def jz : CFrag Id := ⟨Unit, Nat, Nat, fun _ r => (r, if r = 0 then 100 else 4)⟩

example : (CFrag.reifyObj jz).sem () ((0, 37) : Nat × Nat) = ((0, 100) : Nat × Nat) := rfl
example : (CFrag.forgetObj jz).sem () (5 : Nat) = (5 : Nat) := rfl

/-! ## Axioms -/

/-- info: 'Silmaril.Machine.RegisterFragment.OpFrag.supportAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OpFrag.supportAdjunction

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.toOpFullyFaithful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frag.toOpFullyFaithful

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.mapEffect_full' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frag.mapEffect_full

/-- info: 'Silmaril.Machine.RegisterFragment.PMap.isLUB_join' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PMap.isLUB_join

/-- info: 'Silmaril.Machine.RegisterFragment.PMap.compatible_iff_bddAbove' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PMap.compatible_iff_bddAbove

/-- info: 'Silmaril.Machine.RegisterFragment.PMap.toFlat_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PMap.toFlat_join

/-- info: 'Silmaril.Machine.RegisterFragment.PMap.toRel_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PMap.toRel_join

/-- info: 'Silmaril.Machine.RegisterFragment.FlatUB.map_sup_counterexample' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatUB.map_sup_counterexample

/-- info: 'Silmaril.Machine.RegisterFragment.flatLift_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatLift_sup

/-- info: 'Silmaril.Machine.RegisterFragment.Sim.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Sim.comp

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.Hom.sim' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frag.Hom.sim

/-- info: 'Silmaril.Machine.RegisterFragment.CFrag.Hom.reifySim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CFrag.Hom.reifySim

/-- info: 'Silmaril.Machine.RegisterFragment.CFragIso.reify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CFragIso.reify

/-- info: 'Silmaril.Machine.RegisterFrame.fileSubset_lift_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegisterFrame.fileSubset_lift_write

end Silmaril.Machine.RegisterFragment.Examples
