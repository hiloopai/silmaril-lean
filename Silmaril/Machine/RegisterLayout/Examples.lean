module

public import Silmaril.Machine.RegisterLayout.Fragment.Thms

/-!
# Examples: one instruction on a minimal footprint, promoted by a typed rename and add

A toy, ISA-neutral layout (names `src`, `dst`, `r0` … `r2`, `zf`, `acc`; kinds `word`, `bit`,
`wide`), not a model of any instruction set.

1. `inc` is one instruction on the minimal footprint `{src : word, dst : word}`:
   `dst := src + 1`.
2. `toBig` renames `src ↦ r1`, `dst ↦ r2` into the larger layout
   `{r0 : word, r1 : word, r2 : word, zf : bit, acc : wide}`; `r0`, `zf` and `acc` are added.
   Its conditions are checked by `decide`.
3. `incBig := inc.promote toBig` is the same instruction on the larger layout. It writes
   `r2 := r1 + 1` (`incBig_spec`) and leaves the added cells untouched (`incBig_r0`, and
   `incBig_untouched` for every added register).
4. `incArrow` is the arrow of `Frag Id` that `LayoutFrag.toFrag` gives.
5. `acc.lo` is an alias (a view of the `wide` cell `acc`), not a separate cell: writing it
   changes only `acc`.

The end pins the axioms of the main results.
-/

@[expose] public section

namespace Silmaril.Machine.RegisterLayout.Examples

open CategoryTheory RegisterFragment

/-- Register names. -/
inductive Nm | src | dst | r0 | r1 | r2 | zf | acc
  deriving DecidableEq

/-- Register kinds. -/
inductive Kd | word | bit | wide
  deriving DecidableEq

/-- Values of each kind; a `wide` register has a high and a low half. -/
abbrev Val : Kd → Type
  | .word => Nat
  | .bit => Bool
  | .wide => Nat × Nat

/-- The minimal footprint of the instruction. -/
def foot : Finmap (fun _ : Nm => Kd) := List.toFinmap [⟨.src, .word⟩, ⟨.dst, .word⟩]

/-- A larger layout. -/
def big : Finmap (fun _ : Nm => Kd) :=
  List.toFinmap
    [⟨.r0, .word⟩, ⟨.r1, .word⟩, ⟨.r2, .word⟩, ⟨.zf, .bit⟩, ⟨.acc, .wide⟩]

def src : Reg foot := ⟨.src, by decide⟩
def dst : Reg foot := ⟨.dst, by decide⟩
def r0 : Reg big := ⟨.r0, by decide⟩
def r1 : Reg big := ⟨.r1, by decide⟩
def r2 : Reg big := ⟨.r2, by decide⟩
def zf : Reg big := ⟨.zf, by decide⟩
def acc : Reg big := ⟨.acc, by decide⟩

/-! ## One instruction on the minimal footprint -/

/-- `dst := src + 1`, as a total layout fragment with one instruction. -/
def inc : LayoutFrag Nm Id Val where
  layout := foot
  Inst := Unit
  sem _ x := Function.update x dst ((show Nat from x src) + 1)

/-! ## A typed rename and add -/

/-- The name map of the renaming. -/
def toBigNames : Nm → Nm
  | .src => .r1
  | .dst => .r2
  | n => n

/-- `src ↦ r1`, `dst ↦ r2`; kinds kept and names distinct, by `decide`. -/
def toBig : Rename foot big := Rename.ofNames toBigNames (by decide) (by decide)

/-- The promoted instruction. -/
def incBig : LayoutFrag Nm Id Val := inc.promote toBig

/-- The arrow of generic fragments it gives. -/
def incArrow : LayoutFrag.toFrag.obj inc ⟶ LayoutFrag.toFrag.obj incBig :=
  LayoutFrag.toFrag.map (inc.promoteHom toBig)

example : incArrow.frame = frame Val toBig := rfl

theorem toBig_src : toBig src = r1 := rfl
theorem toBig_dst : toBig dst = r2 := rfl

/-- The promoted instruction writes `r2 := r1 + 1`, by the generic update law. -/
theorem incBig_spec (x : RegisterSubset Val big) :
    incBig.sem () x = Function.update x r2 ((show Nat from x r1) + 1) :=
  frame_lift_update toBig dst _ x

/-- `r0` is not a renamed register: it was added. -/
theorem r0_added : ¬ toBig.InImage r0 := by decide

/-- The added cell `r0` is untouched. -/
theorem incBig_r0 (x : RegisterSubset Val big) : incBig.sem () x r0 = x r0 :=
  frame_lift_of_not_image toBig _ x r0_added

/-- Every added cell is untouched. -/
theorem incBig_untouched (x : RegisterSubset Val big) {r : Reg big} (h : ¬ toBig.InImage r) :
    incBig.sem () x r = x r :=
  frame_lift_of_not_image toBig _ x h

/-- A concrete register state of the larger layout. -/
def x₀ : RegisterSubset Val big
  | ⟨.r0, _⟩ => (7 : Nat)
  | ⟨.r1, _⟩ => (41 : Nat)
  | ⟨.r2, _⟩ => (0 : Nat)
  | ⟨.zf, _⟩ => true
  | ⟨.acc, _⟩ => ((3 : Nat), (4 : Nat))
  | ⟨.src, h⟩ | ⟨.dst, h⟩ => absurd h (by decide)

/-- The promoted step computes: `r2` becomes `41 + 1`, and `r0` stays `7`. -/
example :
    (show Nat from incBig.sem () x₀ r2) = 42 ∧ (show Nat from incBig.sem () x₀ r0) = 7 :=
  ⟨rfl, rfl⟩

/-! ## The same, with a fixed address type -/

/-- `dst := src + 1`, then fall through to address `1`. -/
def incC : LayoutCFrag Nm Id Val where
  layout := foot
  Inst := Unit
  Addr := Nat
  sem _ x := (Function.update x dst ((show Nat from x src) + 1), (1 : Nat))

/-- Promoted with the identity on addresses. -/
def incCBig : LayoutCFrag Nm Id Val := incC.promote toBig id

theorem incCBig_spec (x : RegisterSubset Val big) :
    incCBig.sem () x = (Function.update x r2 ((show Nat from x r1) + 1), (1 : Nat)) :=
  congrArg (·, (1 : Nat)) (frame_lift_update toBig dst _ x)

/-! ## An alias is a view, not a cell -/

/-- The low half of the `wide` register `acc`. -/
def accLo : RegisterFrame (RegisterSubset Val big) Nat := view Val big acc (RegisterFrame.snd _ _)

theorem accLo_get_put (x : RegisterSubset Val big) (n : Nat) : accLo.get (accLo.put x n) = n :=
  accLo.get_put x n

/-- Writing the alias changes only its cell. -/
theorem accLo_put_r1 (x : RegisterSubset Val big) (n : Nat) : accLo.put x n r1 = x r1 :=
  view_put_of_ne _ (by decide) x n

/-! ## Axioms

Each main result depends on at most `propext`, `Classical.choice` and `Quot.sound`. -/

/-- info: 'Silmaril.Machine.RegisterLayout.frame_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_comp

/-- info: 'Silmaril.Machine.RegisterLayout.frame_comp_cell' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_comp_cell

/-- info: 'Silmaril.Machine.RegisterLayout.frame_lift_update' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_lift_update

/-- info: 'Silmaril.Machine.RegisterLayout.frame_liftM_of_not_image' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frame_liftM_of_not_image

/-- info: 'Silmaril.Machine.RegisterLayout.LayoutFrag.toFrag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayoutFrag.toFrag

/-- info: 'Silmaril.Machine.RegisterLayout.LayoutFrag.promote_promote' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayoutFrag.promote_promote

/-- info: 'Silmaril.Machine.RegisterLayout.LayoutFrag.Hom.sem_of_not_image' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayoutFrag.Hom.sem_of_not_image

/-- info: 'Silmaril.Machine.RegisterLayout.LayoutCFrag.toCFrag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayoutCFrag.toCFrag

/-- info: 'Silmaril.Machine.RegisterLayout.LayoutCFrag.forget_toFrag' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayoutCFrag.forget_toFrag

/-- info: 'Silmaril.Machine.RegisterLayout.Examples.incBig_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incBig_spec

/-- info: 'Silmaril.Machine.RegisterLayout.Examples.incBig_r0' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incBig_r0

/-- info: 'Silmaril.Machine.RegisterLayout.Examples.incCBig_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incCBig_spec

/-- info: 'Silmaril.Machine.RegisterLayout.Examples.accLo_put_r1' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accLo_put_r1

end Silmaril.Machine.RegisterLayout.Examples
