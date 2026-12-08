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

/-! ## End to end: a register file, opcodes, kinds and simulations

Three `Nat` registers; a two-opcode fragment uses only `r0` and `r1`. A four-opcode view runs it
on the whole file through the subset frame, reindexed by opcode parity; opcode `3` is then made
unsupported. -/

/-- The registers the fragment touches. -/
abbrev Low (r : Fin 3) : Prop := r ≠ 2

/-- The whole register file. -/
abbrev Regs := RegisterFile (Fin 3) Nat

/-- The fragment's registers. -/
abbrev LowRegs := RegisterFile {r : Fin 3 // Low r} Nat

/-- `r0` and `r1` as fragment registers. -/
def r0 : {r : Fin 3 // Low r} := ⟨0, by decide⟩
/-- See `r0`. -/
def r1 : {r : Fin 3 // Low r} := ⟨1, by decide⟩

/-- `true` loads `7` into `r1`; `false` clears `r0`. -/
def low : Frag Id :=
  Frag.ofTotal Bool LowRegs fun b x =>
    if b then RegisterFile.write x r1 7 else RegisterFile.write x r0 0

/-- Even opcodes load, odd ones clear, on the whole file. -/
def wide : Frag Id :=
  low.pull (fun j : Fin 4 => decide (j.val % 2 = 0)) (RegisterFrame.fileSubset Nat Low)

/-- The arrow, by construction. -/
def lowToWide : low ⟶ wide := low.pullHom _ _

/-- Register `2` is untouched by every opcode. -/
example (j : Fin 4) (regs : Regs) : wide.sem j regs 2 = regs 2 :=
  RegisterFrame.subset_put_of_not_mem (fun _ => Nat) Low regs _ (by decide)

/-- An odd opcode clears `r0` of the whole file. -/
example (regs : Regs) : wide.sem (1 : Fin 4) regs = RegisterFile.write regs 0 0 :=
  RegisterFrame.fileSubset_lift_write Low r0 0 regs

/-- The same step with UB-tagged outcomes (none occur), by change of kind. -/
def wideUB : Frag UB := (Frag.mapEffect EffectMap.idUB).obj wide

example (regs : Regs) : wideUB.sem (1 : Fin 4) regs = .ok (RegisterFile.write regs 0 0) :=
  congrArg UB.ok (RegisterFrame.fileSubset_lift_write Low r0 0 regs)

/-- The arrow is a simulation of `wide` by `low` along the frame. -/
example : Sim Relator.id wide low (fun j i => lowToWide.reindex j = i)
    (fun s r => lowToWide.frame.get s = r) :=
  Frag.Hom.sim Relator.id lowToWide

/-- Opcode `3` unsupported. -/
def wideOp : OpFrag Id := ⟨Fin 4, Regs, fun j => if j = 3 then none else some (wide.sem j)⟩

/-- The first three opcodes, total. -/
def wide3 : Frag Id := wide.reindexAlong (Fin.castSucc : Fin 3 → Fin 4)

/-- Each opcode of `wide3` is defined in `wideOp`. -/
def wideOpToWide3 : wideOp ⟶ Frag.toOp.obj wide3 where
  reindex := Fin.castSucc
  frame := RegisterFrame.id _
  sem_le k g h := by
    cases h
    have hk : (Fin.castSucc k : Fin 4) ≠ 3 := by
      intro e
      have h1 := congrArg Fin.val e
      have h2 := (k : Fin 3).isLt
      change (k : Fin 3).val = 3 at h1
      omega
    show (if (Fin.castSucc k : Fin 4) = 3 then none else some (wide.sem k.castSucc)).map _ = _
    simp only [hk, ↓reduceIte]
    rfl

/-- Its transpose: an arrow out of the supported opcodes. -/
def supportToWide3 : OpFrag.support.obj wideOp ⟶ wide3 :=
  (OpFrag.supportAdjunction.homEquiv wideOp wide3).symm wideOpToWide3

example (k : Fin 3) : (supportToWide3.reindex k).1 = k.castSucc := rfl

/-! ## Joins on opcodes and on steps

A step on one register that may be blocked: `FlatUB (Option Nat)`, with `ok none` meaning
**no successor** (an ordinary, specified result) and `undef` meaning **unspecified**. -/

/-- One register's step: a specified result or blocked, UB-aware, unspecified below. -/
abbrev Step := Nat → FlatUB (Option Nat)

/-- Decrement, blocked at zero. -/
def dec : Step := fun n => .ok (if n = 0 then none else some (n - 1))
/-- Decrement, leaving zero unspecified. -/
def decPartial : Step := fun n => if n = 0 then .undef else .ok (some (n - 1))
/-- A different step: identity. -/
def keep : Step := fun n => .ok (some n)

/-- Specifying more refines. -/
example : decPartial ≤ dec := by
  intro n
  by_cases h : n = 0 <;> simp [decPartial, dec, h]

/-- Blocked and a successor conflict: pointwise UB, at that input only. -/
example : (dec ⊔ keep) 0 = .ub := by decide
example : (dec ⊔ decPartial) 0 = .ok none := by decide
example : (dec ⊔ keep) 5 = .ub := by decide

/-- Opcode tables: opcode `true` decrements; `tableB` also defines `false`. -/
def tableA : PMap Bool Step := fun b => if b then some dec else none
/-- See `tableA`. -/
def tableB : PMap Bool Step := fun b => if b then some dec else some keep
/-- A whole-opcode conflict with `tableA` on opcode `true`. -/
def tableC : PMap Bool Step := fun b => if b then some keep else none

example : PMap.Compatible tableA tableB := by
  intro b x y hx hy
  cases b <;> simp_all [tableA, tableB]

example : PMap.join tableA tableB = tableB := by
  funext b
  cases b <;> rfl

/-- A whole-opcode conflict: no common extension at all. -/
example : ¬ BddAbove ({tableA, tableC} : Set (PMap Bool Step)) := by
  rw [← PMap.compatible_iff_bddAbove]
  intro h
  have := congrFun (h true dec keep rfl rfl) 1
  simp [dec, keep] at this

/-- Framing commutes with the pointwise join. -/
example (L : RegisterFrame (Nat × Nat) Nat) :
    flatLiftOption L (dec ⊔ keep) = flatLiftOption L dec ⊔ flatLiftOption L keep :=
  flatLiftOption_sup L dec keep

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

/-- info: 'Silmaril.Machine.RegisterFragment.OpFrag.supportMapEffectNatIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OpFrag.supportMapEffectNatIso

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.toOp_comp_mapEffect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frag.toOp_comp_mapEffect

/-- info: 'Silmaril.Machine.RegisterFragment.CFrag.Hom.reifyRel_total_iff' depends on axioms: [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms CFrag.Hom.reifyRel_total_iff

/-- info: 'Silmaril.Machine.RegisterFragment.flatLiftOption_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flatLiftOption_sup

end Silmaril.Machine.RegisterFragment.Examples
