module

public import Silmaril.Logic.Lem.Library.Word.Bodies.CombineLaws
public import Silmaril.Logic.Lem.Library.Word.Bodies.DivisionLaws
public import Silmaril.Logic.Lem.Standard.Carriers

/-! # A datatype allocation and discriminating uses of the Word certificates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies
open Core Representation

/-- Apply the certificates on the carriers of a real Standard preparation. -/
def prepared {t} (p : Standard.Prepared t) (s : Recognized p.groups) : Shapes (Scalar.types p.types) :=
  p.scalars.eq_types.symm ▸ s.toShapes

namespace Examples

def maybeOk := (maybeGroup []).check?.get (by decide +kernel)
def seqOk := (group [maybeHead] List.mem_cons_self).check?.get (by decide +kernel)
@[instance_reducible] def base := seqOk.install (maybeOk.install .unit)

def shapes : Shapes (Scalar.types base) where
  prior := []
  old := [maybeHead]
  mem := List.mem_cons_self
  maybeLaw := (maybeOk.realizes .unit).congr (by simp [Datatype.Agrees]) (by
    intro i; have hi : i = 0 := Fin.eq_zero i; subst i
    exact seqOk.agrees _ maybeHead List.mem_cons_self)
  sequenceLaw := (seqOk.realizes (maybeOk.install .unit)).congr (by
    intro c h; change c ∈ [maybeHead] at h; cases List.mem_singleton.mp h; rfl)
    (by intro i; have hi : i = 0 := Fin.eq_zero i; subst i; rfl)

example (t) : Compiled.resizeBitSeq shapes t (option shapes .nat (some (0 : Nat)))
    (iso shapes ⟨none,true,[false,true]⟩) = iso shapes ⟨none,true,[false]⟩ := by
  rw [resize_zero]; rfl

example (t) (x : BitSeq) : Compiled.bitSeqNot shapes t (Compiled.bitSeqNot shapes t (iso shapes x)) = iso shapes x := by
  rw [invert_eq, invert_eq, BitSeq.complement_twice]

example (t) : readSeq shapes t (writeSeq shapes t (option shapes .nat (some (3 : Nat))) (-5)) = 3 := by
  erw [read_write_finite shapes t (-5) (n := 3) (by decide)]; decide

example (t) (i : Int) : readSeq shapes t (writeSeq shapes t (option shapes .nat (some (0 : Nat))) i) = i := by
  erw [write_zero, read_write_unbounded]

example (t) : toList shapes t 3 (iso shapes ⟨some 0,true,[false]⟩) = [false,true,true] := by
  rw [toList_eq]; rfl

example (t) : (iso shapes).symm (shr shapes t (iso shapes ⟨some 4,true,[]⟩) 2) =
    ⟨some 4,false,[true,true,true]⟩ := by
  rw [shr_eq, Equiv.symm_apply_apply]; rfl

/-- Right width five wins over left width three. Reversing the arguments
or taking the smaller width would give a different signed value. -/
example (t) :
    readSeq shapes t (binary shapes t (· - ·)
      (iso shapes ⟨some 3,true,[]⟩) (iso shapes ⟨some 5,false,[true,true,true]⟩)) = -8 := by
  rw [binary_finite shapes t (· - ·) _ _ (n := 3) (m := 5) rfl rfl (by decide)]
  decide +kernel

example (V : HOL4.FromLem.Family.Vocabulary 0) :
    Division.rem.hol4 shapes (.hol id id) V = Division.rem.isabelle shapes .isabelle ∧
    Division.quot.hol4 shapes (.hol id id) V ≠ Division.quot.isabelle shapes .isabelle := by
  rw [Division.cross_target_iff, ne_eq, Division.cross_target_iff]
  exact ⟨rfl, fun h => Int.one_ne_zero (congrFun h 1)⟩

/-- With a divergent zero-divisor choice the HOL4 implementation
passes its own equation and fails the actual Isabelle equation. -/
example (V : HOL4.FromLem.Family.Vocabulary 0) :
    let g := Division.quot.hol4 shapes (.hol id id) V
    Division.quot.hol4Accepts shapes (.hol id id) V g ∧
      ¬Division.quot.isabelleAccepts shapes .isabelle g := by
  dsimp only
  rw [Division.hol4_accepts_iff, Division.isabelle_accepts_iff, Division.cross_target_iff]
  exact ⟨rfl, fun h => Int.one_ne_zero (congrFun h 1)⟩

example (p : Numbers.Profile) :
    Transfer.project shapes p.target 8 (Division.quot.run shapes p
      (Transfer.represent shapes p.target (-11#8)) (Transfer.represent shapes p.target 4#8)) ≠
        Arithmetic.signedDivide.run (-11#8) 4#8 := by
  rw [ne_eq, Division.machine_iff shapes p (by decide) _ _ (by decide)]
  decide +kernel

/-- A choice of 256 at a zero divisor disappears in a byte. -/
example (x : BitVec 8) :
    let p := Numbers.Profile.hol (fun _ => 256) id
    Transfer.project shapes p.target 8 (Division.quot.run shapes p
      (Transfer.represent shapes p.target x) (Transfer.represent shapes p.target (0 : BitVec 8))) =
        Arithmetic.signedDivide.run x 0 := by
  intro p
  exact (Division.machine_zero_iff shapes p (by decide) x).mpr (dvd_refl 256)

/-- The first operand has no explicit prefix. Its sign supplies every
missing bit. A symmetric operator could hide a reversal of the inputs. -/
example (t) :
    (iso shapes).symm (combine shapes t (fun a b => a && !b)
      (iso shapes ⟨none,true,[]⟩) (iso shapes ⟨some 4,false,[true]⟩)) =
        ⟨none,true,[false]⟩ := by
  rw [combine_eq, Equiv.symm_apply_apply]; rfl

/-- Substituting OR for XOR fails the translated definition. -/
example (t) :
    ¬(ToIsabelle.Declaration.equation (Elaboration.define (Bitwise.term shapes t .lxor)) _ .fresh).valid
      (ToIsabelle.encodeTable ((Bitwise.parent shapes t).candidate
        (binaryView shapes (BitSeq.combine (BitSeq.logical .lor))))) := by
  rw [Bitwise.isabelle_iff]
  intro h
  cases congrArg (fun f => (f ⟨none,true,[]⟩ ⟨none,true,[]⟩).sign) h

/-- The signed list reader is accepted for every HOL4 vocabulary. -/
example (V : HOL4.FromLem.Family.Vocabulary 0) :
    let d := Operation.readList
    (HOL4.kernelRoom V.ops).Sat (.mk (d.groundModel shapes .hol V (d.reference shapes)).toKernel)
      (d.ground shapes .hol V).lower :=
  (Operation.cross_target shapes .readList V shapes Operation.readList.algorithm).2
    ((Operation.isabelle_candidate shapes .isabelle .readList _).2 rfl)

private theorem not_identity : (id : BitSeq → BitSeq) ≠ Operation.invert.algorithm := by
  intro h
  have e : false = true := congrArg BitSeq.sign (congrFun h ⟨none, false, []⟩)
  cases e

/-- The same typed mutation that the replay rejects fails in sorted HOL. -/
example (V : HOL4.FromLem.Family.Vocabulary 0) :
    let d := Operation.invert
    ¬(HOL4.kernelRoom V.ops).Sat (.mk (d.groundModel shapes .hol V (d.view shapes id)).toKernel)
      (d.ground shapes .hol V).lower := by
  intro d h
  have ok := (Operation.cross_target shapes .invert V shapes id).1 h
  exact not_identity ((d.view shapes).injective ((d.isabelle_candidate shapes .isabelle _).1 ok))

/-- A constant empty writer loses the accumulator even at remainder zero. -/
example (t) : ¬(Recurrence.digits.isabelle shapes t).valid
    (ToIsabelle.encodeTable (Recurrence.digits.candidate shapes t (fun _ _ => []))) := by
  intro h
  have e := (Recurrence.isabelle_candidate shapes t .digits _).mp h
  have h₀ : ([] : List Bool) = [true] ++ BitSeq.digits 0 := congrFun (congrFun e [true]) (0 : Nat)
  cases h₀

end Examples
end Silmaril.Logic.Lem.Library.Word.Bodies
