module

public import Silmaril.SSA.HigherEEC.Instructions
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms
public import Silmaril.SSA.Krishnaswami.Model.ConsistentEEC.Thms
public import Silmaril.SSA.HigherEEC.Sound
public import Silmaril.SSA.HigherEEC.Derived
public import Silmaril.SSA.HigherEEC.ExpansionThms
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! # Stored computation example from Neel Krishnaswami's purity discussion (§8.12) -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Examples

open _root_.SSA (Sig Model)
open _root_.SSA.EEC _root_.SSA.TypeModel CategoryTheory

variable (S : Sig)

/-- Release the incoming unit and force the stored thunk. No instruction or loop occurs. -/
def resume : Cmp S [.U (.F .unit)] (some (.F .unit)) (.F .unit) :=
  .lettens .stoup (.letstar .stoup (.force (.var (.s .z))))

theorem resume_excluded : (resume S).isPure = false := rfl

variable [IsEmpty S.POp]

def resumeK := Model.toK ((relInterp S).ret (.ret .unit)) ((relInterp S).ret (.ret .unit))
  ((relInterp S).interpC (resume S))

/-- At an empty stored relation even the unit result is unavailable. -/
theorem resume_empty :
    ¬ resumeK S ((PUnit.unit, fun _ _ => False), PUnit.unit) PUnit.unit (PUnit.unit, PUnit.unit) := by
  rintro ⟨_, _, _, ⟨_, _, _, _, _, _, h⟩, _⟩
  exact h

theorem resume_not_pure : ¬ ∃ v, resumeK S = relElgot.Kd.pure v := by
  rintro ⟨v, h⟩
  apply resume_empty S
  rw [h]; rfl

/-- Even the full source theory cannot turn this application into a pure term. -/
theorem resume_no_pure_equivalent (t : Cmp S [.U (.F .unit)] (some (.F .unit)) (.F .unit))
    (ht : t.isPure = true) : ¬ CEq Side.pure (resume S) t := by
  intro h; apply resume_not_pure S
  rw [resumeK, Interp.sound_cmp_pure (I := relInterp S) h]
  exact (relInterp S).toK_pure_ret (S₁ := .ret .unit) (S₁' := .ret .unit) t ht

/-- Adding ordinary arrows and the new equations still cannot purify this application. -/
theorem resume_no_higher_pure_equivalent (t : Cmp S [.U (.F .unit)] (some (.F .unit)) (.F .unit))
    (ht : t.isPure = true) : ¬ Eqn (K := noConstants S) (.compute (resume S)) (.compute t) := by
  intro h; apply resume_not_pure S
  rw [resumeK, (compute_iff _ _ _ _).mp (sound (relInterp S) (emptyEnv _) h)]
  exact (relInterp S).toK_pure_ret (S₁ := .ret .unit) (S₁' := .ret .unit) t ht

variable {S} {K : Constants S} (A : Value S.Base)

/-- Take a function as an argument, capture it and use it twice. -/
def square : Term K (.fn A A) (.fn A A) :=
  .lam (.app .fst (.app .fst .snd))

theorem square_apply (f : vt (relInterp S) A ⟶ vt (relInterp S) A) (a : vt (relInterp S) A) :
    (eval (relInterp S) (emptyEnv _) (square A) f).hom a = f (f a) := rfl

omit [IsEmpty S.POp] in
/-- The first pass squares the stored function. The feedback port carries the result. -/
theorem square_loop {X : Value S.Base} :
    let p := Ports.one (.fn A A)
    let t : Term K X _ := .mapRet p p (.comp .snd (square A))
    Eqn (Term.twoStep p p t) (.casesC t .linId) :=
  Eqn.twoStep _ _ _

omit [IsEmpty S.POp] in
/-- Dually, the first label passes the squared function to the external label. -/
theorem square_labels {X : Value S.Base} :
    let p := Ports.one (.fn A A)
    let t : Term K X _ := .mapLab p p (.comp .snd (square A))
    Eqn (Term.twoLabels p p t) (.pairC t .linId) :=
  Eqn.twoLabels _ _ _

section Independent

open Expansion

/-- One effectful instruction from unit to unit. -/
abbrev signal : Sig := ⟨Empty, Empty, Unit, Empty.elim, Empty.elim, fun _ => .unit, fun _ => .unit⟩

/-- The direct instruction always returns. Label success is independent. -/
def switch (p : Prop) : Interp signal relElgot.{0} where
  base := Empty.elim
  pop x := x.elim
  eopD _ := ↾fun _ _ _ => True
  eopL _ := ↾fun _ _ _ => p

def invoke : Cmp signal [] (some (.arr .unit .ans)) .ans := .opl () .unit .stoup

theorem same_direct : (switch True).eopD = (switch False).eopD := rfl

theorem invoke_iff (p : Prop) :
    run (switch p) (expandC invoke) PUnit.unit (PUnit.unit, PUnit.unit) PUnit.unit ↔ p := by
  rw [eq_of_heq (expandC_agrees (switch p) invoke)]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩

theorem different_labels : run (switch True) (expandC invoke) ≠ run (switch False) (expandC invoke) := by
  intro h
  have hp := (invoke_iff True).mpr trivial
  rw [h, invoke_iff] at hp; exact hp

end Independent
end Silmaril.SSA.HigherEEC.Examples
