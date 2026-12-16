module

public import Silmaril.SSA.HigherEEC.Terms

/-! # Interpretation of higher-order values and linear computations -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Sig Model ElgotModel Distributive)
open _root_.SSA.EEC (Interp)
open StrongIndexed.Closed (unc)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  [MonoidalClosed V] {S : Sig} {N : ElgotModel V} (I : Interp S N)

/-- Interpret extra constants by closed values, including functions or linear procedures. -/
abbrev Environment (K : Constants S) := ∀ {A}, K A → (𝟙_ V ⟶ vt I A)

def emptyEnv : Environment I (noConstants S) := fun x => x.elim

/-- Transport just the domain and codomain of a native judgment. -/
def move {X Y X' Y' : V} (x : X' = X) (y : Y' = Y) (f : X ⟶ Y) : X' ⟶ Y' :=
  cast (congrArg₂ (fun X Y : V => X ⟶ Y) x y).symm f

variable {K : Constants S} (e : Environment I K)

/-- No fresh iteration operation is assumed. Use the two native iterators on
the copowers and powers of the higher-order payloads. -/
def eval : {X Y : Value S.Base} → Term K X Y → (vt I X ⟶ vt I Y)
  | _, _, .value a => move (context_eq I _) (valObj_ofValue _ _ _) (I.interpV a)
  | _, _, .compute t =>
    move (context_eq I _) (congrArg₂ N.hom (stoup_eq I _) (compObj_ofComputation _ _ _))
      (I.interpC t)
  | _, _, .const c => toUnit _ ≫ e c
  | _, _, .id => 𝟙 _
  | _, _, .comp f g => eval f ≫ eval g
  | _, _, .unit => toUnit _
  | _, _, .pair f g => lift (eval f) (eval g)
  | _, _, .fst => fst _ _
  | _, _, .snd => snd _ _
  | _, _, .inl => Distributive.inl _ _
  | _, _, .inr => Distributive.inr _ _
  | _, _, .abort => Distributive.abort
  | _, _, .cases f g => Distributive.case (eval f) (eval g)
  | _, _, .lam f => (unc _ _ _).symm (eval f)
  | _, _, .unlam f => unc _ _ _ (eval f)
  | _, _, .linId => toUnit _ ≫ N.id _
  | _, _, .seq f g => N.comp (eval f) (eval g)
  | _, _, .cur f => N.cur (eval f)
  | _, _, .ev => N.ev _ _
  | _, _, .cocur f => N.cocur (eval f)
  | _, _, .inn => N.inn _ _
  | _, _, .pairC f g => N.pair (eval f) (eval g)
  | _, _, .fstC => toUnit _ ≫ N.pfst _ _
  | _, _, .sndC => toUnit _ ≫ N.psnd _ _
  | _, _, .top => toUnit _ ≫ N.bang _
  | _, _, .casesC f g => N.copair (eval f) (eval g)
  | _, _, .inlC => toUnit _ ≫ N.cinl _ _
  | _, _, .inrC => toUnit _ ≫ N.cinr _ _
  | _, _, .empty => toUnit _ ≫ N.init _
  | _, _, .mapRet p q f => Model.ofK (p.ret I) (q.ret I) (N.Kd.pure (eval f))
  | _, _, .mapLab p q f =>
    Model.ofK (M := N.toModel.dual) (p.lab I) (q.lab I) (N.Kl.pure (eval f))
  | _, _, .iter p q t => Model.it N.itD (p.ret I) (q.ret I) (eval t)
  | _, _, .fix p q t => Model.it (M := N.toModel.dual) N.itL (q.lab I) (p.lab I) (eval t)

end Silmaril.SSA.HigherEEC
