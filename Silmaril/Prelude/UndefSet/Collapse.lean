module

public import Silmaril.Prelude.UndefSet.Defs
public import Silmaril.Prelude.Definedness.Collapse.Thms

/-! # The collapse as `Undef`

Bridges between the generic collapse of `Silmaril.Prelude.Definedness.Collapse` and the
value-level marker `Undef` of `Silmaril.Prelude.UndefSet.Defs`, built from the existing `Option`
equivalences on both sides (`Collapse.equivOption`, `equivOptionOfUnique`, `Undef.equivOption`).
No instance is declared, and none is required: the tag behaviour is stated as equations.

* `Collapse.equivUndef u : Collapse α ≃ Undef (DefinedValues α)`, for a supplied undefined
  value `u` and a decision procedure for definedness. It does not depend on `u`
  (`Collapse.equivUndef_eq`). `Collapse.equivUndefOfHasUndef` takes the marker as `u`, and
  `Collapse.equivUndefClassical` decides definedness classically.
* `equivUndefOfUnique hU : α ≃ Undef (DefinedValues α)`: with a marker that is the only
  undefined value, `α` itself has this shape, compatibly with the collapse
  (`Collapse.equivUndef_mk`).

Defined values go to `.defined` and every undefined value to `.undef`. With nothing undefined
the collapse is `DefinedValues α` instead (`Collapse.equivOfAllDefined`), with no marker.
-/

@[expose] public section

namespace Silmaril

universe u

variable {α : Type u} [HasDefinedness α]

namespace Collapse

/-- Given an undefined value `u`, the collapse is `Undef (DefinedValues α)`. -/
def equivUndef [DecidablePred (IsDefined : α → Prop)] (u : UndefinedValues α) :
    Collapse α ≃ Undef (DefinedValues α) :=
  (equivOption u).trans Undef.equivOption.symm

/-- `equivUndef` with the chosen marker as the undefined value. -/
def equivUndefOfHasUndef [HasUndef α] [DecidablePred (IsDefined : α → Prop)] :
    Collapse α ≃ Undef (DefinedValues α) :=
  equivUndef ⟨undef, undef_not_defined⟩

/-- `equivUndef`, deciding definedness classically. -/
noncomputable def equivUndefClassical (u : UndefinedValues α) :
    Collapse α ≃ Undef (DefinedValues α) := by
  classical exact equivUndef u

section Laws

variable [DecidablePred (IsDefined : α → Prop)] (u : UndefinedValues α)

@[simp] theorem equivUndef_mk_of_isDefined {a : α} (h : IsDefined a) :
    equivUndef u (mk a) = .defined ⟨a, h⟩ := by
  simp [equivUndef, h]; rfl

@[simp] theorem equivUndef_mk_of_isUndefined {a : α} (h : IsUndefined a) :
    equivUndef u (mk a) = .undef := by
  simp [equivUndef, h]; rfl

@[simp] theorem equivUndef_symm_defined (x : DefinedValues α) :
    (equivUndef u).symm (.defined x) = mk x.1 := rfl

@[simp] theorem equivUndef_symm_undef : (equivUndef u).symm .undef = mk u.1 := rfl

/-- `.undef` comes back as the class of every undefined value. -/
theorem equivUndef_symm_undef_eq_mk {a : α} (h : IsUndefined a) :
    (equivUndef u).symm .undef = mk a :=
  mk_eq_mk_of_isUndefined u.2 h

/-- The equivalence does not depend on the supplied undefined value. -/
theorem equivUndef_eq (v : UndefinedValues α) : equivUndef u = equivUndef v :=
  Equiv.ext fun _ => rfl

/-- Every decision procedure gives the classical equivalence. -/
theorem equivUndef_eq_classical : equivUndef u = equivUndefClassical u := by
  unfold equivUndefClassical
  congr
  exact Subsingleton.elim _ _

end Laws

end Collapse

/-- With a marker that is the only undefined value, `α ≃ Undef (DefinedValues α)`. -/
def equivUndefOfUnique [HasUndef α] [DecidablePred (IsDefined : α → Prop)]
    (hU : UniqueUndefined α) : α ≃ Undef (DefinedValues α) :=
  (equivOptionOfUnique hU).trans Undef.equivOption.symm

section Unique

variable [HasUndef α] [DecidablePred (IsDefined : α → Prop)] (hU : UniqueUndefined α)

@[simp] theorem equivUndefOfUnique_of_isDefined {a : α} (h : IsDefined a) :
    equivUndefOfUnique hU a = .defined ⟨a, h⟩ :=
  congrArg Undef.equivOption.symm (equivOptionOfUnique_defined hU ⟨a, h⟩)

/-- Every undefined value goes to `.undef`. -/
@[simp] theorem equivUndefOfUnique_of_isUndefined {a : α} (h : IsUndefined a) :
    equivUndefOfUnique hU a = .undef := by
  rw [hU.isUndefined_iff.1 h]
  exact congrArg Undef.equivOption.symm (equivOptionOfUnique_undef hU)

@[simp] theorem equivUndefOfUnique_symm_defined (x : DefinedValues α) :
    (equivUndefOfUnique hU).symm (.defined x) = x.1 := rfl

@[simp] theorem equivUndefOfUnique_symm_undef : (equivUndefOfUnique hU).symm .undef = undef :=
  rfl

/-- The shape of `α` and the shape of its collapse agree through `mk`. -/
theorem Collapse.equivUndef_mk (v : UndefinedValues α) (a : α) :
    Collapse.equivUndef v (Collapse.mk a) = equivUndefOfUnique hU a := by
  by_cases h : IsDefined a
  · simp [h]
  · simp [show IsUndefined a from h]

end Unique

end Silmaril
