module

public import Silmaril.SSA.HigherEEC.Expansion
public import Silmaril.SSA.HigherEEC.Interpretation

/-! # Bijection between native interpretations and closed function environments -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Expansion

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open _root_.SSA (Sig Distributive ElgotModel)
open _root_.SSA.EEC (Interp VTy CTy vty ofTy)
open StrongIndexed.Closed (unc unc_comp)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V}

/-- The unique instruction-free interpretation with these base types. -/
@[reducible] def ground (N : ElgotModel V) (b : S.Base → V) : Interp (bare S) N where
  base := b
  pop x := x.elim
  eopD x := x.elim
  eopL x := x.elim

/-- Transpose a source operation to a closed function of the translated type. -/
def arrow (N : ElgotModel V) (b : S.Base → V) (A B : VTy S.Base) :
    (vty N.toModel b A ⟶ vty N.toModel b B) ≃
      (𝟙_ V ⟶ vt (ground N b) (.fn (ofValue A) (ofValue B))) :=
  (Equiv.cast (congrArg₂ (fun X Y : V => X ⟶ Y)
    (valObj_ofValue N.toModel b A) (valObj_ofValue N.toModel b B)).symm).trans
    ((λ_ _).symm.homFromEquiv.trans (unc _ _ _).symm)

def symbols (I : Interp S N) : Environment (ground N I.base) (Symbol S)
  | _, .pure p => arrow N I.base _ _ (I.pop p)
  | _, .direct f => arrow N I.base _ (.U (.F (ofTy (S.etrg f)))) (I.eopD f)
  | _, .label f => arrow N I.base _ (.lolli (.arr (ofTy (S.etrg f)) .ans) .ans) (I.eopL f)

/-- Recover all three primitive maps from arbitrary closed function values. -/
def restore (b : S.Base → V) (e : Environment (ground N b) (Symbol S)) : Interp S N where
  base := b
  pop p := (arrow N b _ _).symm (e (.pure p))
  eopD f := (arrow N b _ (.U (.F (ofTy (S.etrg f))))).symm (e (.direct f))
  eopL f := (arrow N b _ (.lolli (.arr (ofTy (S.etrg f)) .ans) .ans)).symm (e (.label f))

theorem restore_symbols (I : Interp S N) : restore I.base (symbols I) = I := by
  cases I
  unfold restore
  congr 1 <;> funext f <;> simp only [symbols, Equiv.symm_apply_apply]

theorem recover_symbol (b : S.Base → V) (e : Environment (ground N b) (Symbol S))
    {A : Value S.Base} (c : Symbol S A) : symbols (restore b e) c = e c := by
  cases c <;> simp only [symbols, restore] <;> exact Equiv.apply_symm_apply _ _

theorem symbols_restore (b : S.Base → V) (e : Environment (ground N b) (Symbol S)) :
    (symbols (restore b e) : Environment (ground N b) (Symbol S)) = @e :=
  funext fun _ => funext fun c => recover_symbol b e c

def symbolsEquiv (S : Sig) (N : ElgotModel V) :
    Interp S N ≃ (b : S.Base → V) × Environment (ground N b) (Symbol S) where
  toFun I := ⟨I.base, symbols I⟩
  invFun s := restore s.1 s.2
  left_inv := restore_symbols
  right_inv s := congrArg (Sigma.mk s.1) (symbols_restore s.1 s.2)

abbrev run (I : Interp S N) {X Y : Value S.Base} (t : Code S X Y) : vt I X ⟶ vt I Y :=
  eval (ground N I.base) (symbols I) t

end Silmaril.SSA.HigherEEC.Expansion
