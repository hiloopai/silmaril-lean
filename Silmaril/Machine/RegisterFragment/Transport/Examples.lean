module

public import Silmaril.Machine.RegisterFragment.Transport.Thms
public import Silmaril.Machine.RegisterFragment.OpControl.Thms
public import Silmaril.Machine.RegisterFragment.Control.Thms

/-!
# Examples: relational transport, relators along embeddings, opcode-partial control

Toy, ISA-neutral instances on `Nat` registers, not models of any instruction set.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment.TransportExamples

open CategoryTheory

/-! ## A structural arrow, transported and composed with a refinement

`incr` increments one register. `incrPair` runs it on the first of two registers. The abstract
`grow` may move the register to any larger value. -/

/-- Increment one register. -/
def incr : Frag Id := Frag.ofTotal Unit Nat fun _ n => n + 1

/-- `incr` on the first of two registers. -/
def incrPair : Frag Id := incr.frameIn (RegisterFrame.fst Nat Nat)

/-- The framing arrow. -/
def incrToPair : incr ⟶ incrPair := incr.frameInHom _

/-- Any larger value. -/
def grow : Frag Set := ⟨Unit, Nat, fun _ n => {m | n < m}⟩

/-- `incr`, read relationally, refines `grow`. -/
def incrGrow : SimCat.of Relator.set ((Frag.mapEffect EffectMap.idSet).obj incr) ⟶
    SimCat.of Relator.set grow :=
  ⟨Eq, Eq, by
    rintro _ _ rfl n _ rfl a ha
    exact ⟨a, (Set.mem_singleton_iff.mp ha) ▸ Nat.lt_succ_self n, rfl⟩⟩

/-- Transport the framing arrow, read it relationally, and compose with the refinement: the
pair machine is simulated by `grow` on its first register. -/
def pairGrow : SimCat.of Relator.set ((Frag.mapEffect EffectMap.idSet).obj incrPair) ⟶
    SimCat.of Relator.set grow :=
  (SimCat.mapEffect EffectMap.idSet EffectMap.idSet_preserves).map
      ((SimCat.transport Relator.id).map incrToPair.op) ≫ incrGrow

/-- The composite relates a pair to its first register. -/
example (s : Nat × Nat) (m : Nat) : pairGrow.state s m ↔ s.1 = m :=
  ⟨fun ⟨_, h, h'⟩ => h.trans h', fun h => ⟨_, rfl, h⟩⟩

/-- Transport then change of kind is change of kind then transport, here by `rfl`. -/
example : (SimCat.mapEffect EffectMap.idSet EffectMap.idSet_preserves).map
      ((SimCat.transport Relator.id).map incrToPair.op) =
    (SimCat.transport Relator.set).map ((Frag.mapEffect EffectMap.idSet).map incrToPair).op :=
  rfl

/-! ## Blocked, unsupported and UB

`Option → Set` preserves simulations but does not reflect them. -/

/-- Always blocked. -/
abbrev stuck : Frag Option := ⟨Unit, Nat, fun _ _ => none⟩

/-- Always a successor. -/
abbrev stay : Frag Option := ⟨Unit, Nat, fun _ n => some n⟩

/-- Blocked does not refine a successor along `Relator.option`... -/
example : ¬ Sim Relator.option stuck stay Eq Eq := fun h => h () () rfl 0 0 rfl

/-- ...but does along the forward `Relator.set`, after `Option → Set`. -/
example : Sim Relator.set ((Frag.mapEffect EffectMap.optionSet).obj stuck)
    ((Frag.mapEffect EffectMap.optionSet).obj stay) Eq Eq :=
  fun _ _ _ _ _ _ _ ha => absurd (show (none : Option Nat) = some _ from ha) nofun

/-- The two embeddings of a total step into relational UB-aware steps agree. -/
example : (Frag.mapEffect EffectMap.idUB ⋙ Frag.mapEffect EffectMap.ubSetUB).obj incr =
    (Frag.mapEffect EffectMap.idSet ⋙ Frag.mapEffect EffectMap.setSetUB).obj incr := by
  rw [Frag.mapEffect_diamond]

/-! ## Opcode-partial control, executable

Opcode `0` branches to `100` on zero and falls through to `4`; opcode `1` is unsupported;
opcode `2` decrements and is **blocked** (no successor) at zero. -/

/-- The table. -/
abbrev jumps : OpCFrag Option :=
  ⟨Fin 3, Nat, Nat, fun
    | 0 => some fun r => some (r, if r = 0 then 100 else 4)
    | 1 => none
    | 2 => some fun r => if r = 0 then none else some (r - 1, 4)⟩

#guard (jumps.sem 1).isNone
#guard ((jumps.sem 0).map (· 0)) == some (some (0, 100))
#guard ((jumps.sem 2).map (· 0)) == some none
#guard ((jumps.sem 2).map (· 5)) == some (some (4, 4))

/-- Forgetting the address keeps the registers and the unsupported opcode. -/
example : ((OpCFrag.forget.obj jumps).sem (0 : Fin 3)).map (fun g => (g (7 : Nat) : Option Nat)) =
    some (some 7) := rfl
example : (OpCFrag.forget.obj jumps).sem (1 : Fin 3) = none := rfl

/-- Unsupported and blocked are different: opcode `1` has no semantics, opcode `2` has one that
returns no successor. -/
example : (jumps.sem 1).isNone ∧ (jumps.sem 2).isSome := ⟨rfl, rfl⟩

/-- The supported part: two opcodes. -/
example : (OpCFrag.support.obj jumps).sem ⟨(0 : Fin 3), rfl⟩ (0 : Nat) =
    (some ((0 : Nat), (100 : Nat)) : Option (Nat × Nat)) := rfl

/-- The two supported opcodes, total, as a `CFrag`. -/
def jumps2 : CFrag Option :=
  ⟨Bool, Nat, Nat, fun b r =>
    if b then (if r = 0 then none else some (r - 1, 4)) else some (r, if r = 0 then 100 else 4)⟩

/-- Every opcode of `jumps2` is defined in `jumps`. -/
def jumpsToJumps2 : jumps ⟶ CFrag.toOp.obj jumps2 where
  reindex := fun b : Bool => if b then (2 : Fin 3) else 0
  frame := RegisterFrame.id _
  addr a := a
  sem_le b g h := by
    cases h
    cases b <;> exact congrArg some (funext fun r => by cases r <;> rfl)

/-- Its transpose under `support ⊣ toOp`. -/
def supportToJumps2 : OpCFrag.support.obj jumps ⟶ jumps2 :=
  (OpCFrag.supportAdjunction.homEquiv jumps jumps2).symm jumpsToJumps2

example : (supportToJumps2.reindex (true : Bool)).1 = (2 : Fin 3) := rfl

/-- The support square at `jumps`: the identity-framed relabelling. -/
example (j : (OpFrag.support.obj (OpCFrag.forget.obj jumps)).Inst) :
    ((OpCFrag.supportForgetIso jumps).hom.reindex j).1 = j.1 := rfl

/-- Transport of the supported part of an opcode-partial control fragment, by composition. -/
example (L : Relator Option) : (OpCFrag Option)ᵒᵖ ⥤ SimCat L :=
  OpCFrag.support.op ⋙ CFrag.forget.op ⋙ SimCat.transport L

/-! ## Axioms -/

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.transport

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.transportRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.transportRev

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.transport_not_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.transport_not_faithful

/-- info: 'Silmaril.Machine.RegisterFragment.Frag.Hom.toSim_eq_toSim_iff' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Frag.Hom.toSim_eq_toSim_iff

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.transport_comp_mapEffect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.transport_comp_mapEffect

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.mapEffect_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.mapEffect_full

/-- info: 'Silmaril.Machine.RegisterFragment.EffectMap.optionSet_not_reflects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EffectMap.optionSet_not_reflects

/-- info: 'Silmaril.Machine.RegisterFragment.EffectMap.setSetUB_reflects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EffectMap.setSetUB_reflects

/-- info: 'Silmaril.Machine.RegisterFragment.SimCat.mapEffect_diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SimCat.mapEffect_diamond

/-- info: 'Silmaril.Machine.RegisterFragment.EffectMap.blocked_ne_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EffectMap.blocked_ne_ub

/-- info: 'Silmaril.Machine.RegisterFragment.OpCFrag.supportAdjunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OpCFrag.supportAdjunction

/-- info: 'Silmaril.Machine.RegisterFragment.OpCFrag.supportForgetNatIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OpCFrag.supportForgetNatIso

/-- info: 'Silmaril.Machine.RegisterFragment.CFrag.toOp_comp_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CFrag.toOp_comp_forget

/-- info: 'Silmaril.Machine.RegisterFragment.CFrag.mapEffect_comp_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CFrag.mapEffect_comp_forget

/-- info: 'Silmaril.Machine.RegisterFragment.CFrag.toOpFullyFaithful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CFrag.toOpFullyFaithful

end Silmaril.Machine.RegisterFragment.TransportExamples
