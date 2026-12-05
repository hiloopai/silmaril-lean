module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Norm

/-! # Finite packet normalization

**The retraction kit** (`Retract`, in the proof module). Each retraction is
proved in substitution form: for operation-free (hence pure) `enc` and
`dec`, `let x := enc p; dec x ≡ dec[enc p/x]` by `letBeta`, so retractions
compose by substitution.
- `refl` and `trans`;
- `unitL : unit × X ⇄ X` (`pairEta`, `unitEta`);
- `prodR : (X ⇄ X') → C × X ⇄ C × X'`. The pair binders commute outwards,
  then `pairBeta` and `letBeta` apply the component retraction;
- `sumC : (A ⇄ A') → (B ⇄ B') → A + B ⇄ A' + B'`, by case-of-case,
  `caseBeta` and `caseEta`;
- `distrib : (A + B) × C ⇄ A × C + B × C`. The case binding commutes
  outwards, each arm reduces on known constructors, and coprod-eta
  reassembles the pair.

No product is read as a sum: every step is a derivable LetIter equation.

**Packets** (`rowNorm_nonempty'`, `isEnum_enumL'`). Take register types
built from `unit` and `+` (`isUC`). A row with a `unit` argument and the
packet of those registers, `unit × (T₁ × (… × (Tₖ × unit)))`, retracts onto
the enumeration `enumL Ts = T₁ ⊗ (… ⊗ (Tₖ ⊗ unit))`. A row with an
argument `P` built from `unit` and `+`, `P × packL Ts`, retracts onto
`P ⊗ enumL Ts` (`argNorm_nonempty'`). This is exactly the
data `reparam_equiv'` and `Witness.regionValidity_iff_obs_reparam` take to
move several-register rows to enumeration rows.

**Excluded.** `empty` register types: retracting a product with `empty`
would need an absurdity law that is not assumed here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- **Several-register rows retract onto an enumeration.** -/
theorem rowNorm_nonempty' (Ts : List (Ty α)) (h : ∀ T ∈ Ts, isUC T = true) :
    Nonempty (Retract Φ pe (regRowTy Ts) (enumL Ts)) :=
  ⟨rowNorm Ts h⟩

/-- **Rows with a finite argument retract onto an enumeration**: the true
packet `P × (T₁ × (… × (Tₖ × unit)))` of an argument and the registers
retracts onto `P ⊗ enumL Ts`, the product distributed over the argument's
sums. -/
theorem argNorm_nonempty' (P : Ty α) (hP : isUC P = true) (Ts : List (Ty α)) (h : ∀ T ∈ Ts, isUC T = true) :
    Nonempty (Retract Φ pe (argRowTy P Ts) (enumMul P (enumL Ts))) :=
  ⟨argNorm P hP Ts h⟩

omit [HasTy Φ (Ty α)] in
theorem isEnum_enumMul' (P : Ty α) (hP : isUC P = true) {E : Ty α} (hE : IsEnum E) : IsEnum (enumMul P E) :=
  isEnum_enumMul P hP hE

omit [HasTy Φ (Ty α)] in
theorem isEnum_enumL' (Ts : List (Ty α)) (h : ∀ T ∈ Ts, isUC T = true) : IsEnum (enumL Ts) :=
  isEnum_enumL Ts h

/-- **Two Boolean registers**: `unit × (Bool × (Bool × unit))` retracts onto
`(unit + unit) + (unit + unit)`, one summand per pair of values. -/
theorem twoBool_norm :
    enumL [(Ty.coprod Ty.unit Ty.unit : Ty α), Ty.coprod Ty.unit Ty.unit] =
        Ty.coprod (Ty.coprod Ty.unit Ty.unit) (Ty.coprod Ty.unit Ty.unit) ∧
      Nonempty (Retract Φ pe (regRowTy [(Ty.coprod Ty.unit Ty.unit : Ty α), Ty.coprod Ty.unit Ty.unit])
        (Ty.coprod (Ty.coprod Ty.unit Ty.unit) (Ty.coprod Ty.unit Ty.unit))) :=
  ⟨rfl, rowNorm_nonempty' _ (by simp [isUC])⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
