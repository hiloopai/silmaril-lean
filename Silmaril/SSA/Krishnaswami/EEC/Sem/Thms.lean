module

public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/Sem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# EEC†: interpretation in an Elgot model (proofs.md §8.4)

A value `Γ ⊢ v : A` denotes a map `⟦Γ⟧ ⟶ ⟦A⟧` of `V`.  A computation `Γ | Δ ⊢ t : Q` denotes a map
from `Δ̄` to `⟦Q⟧` in context `⟦Γ⟧`, where `Δ̄` is `I` for the empty stoup and `⟦P⟧` for `z : P`.

A returner type denotes a copower of `I` and a label type a power of `R` (proofs.md §8.4(b)).
iter and fix are interpreted through the Kleisli forms of maps between them.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace EEC

/-! ## Types -/

mutual
/-- The object of `V` denoted by a value type. -/
@[reducible]
def vty {B : Type} (M : Model V) (base : B → V) : VTy B → V
  | .base X => base X
  | .unit => 𝟙_ V
  | .prod A A' => vty M base A ⊗ vty M base A'
  | .zero => 𝟘_ V
  | .sum A A' => vty M base A ⊕ₒ vty M base A'
  | .lolli P Q => M.hom (cty M base P) (cty M base Q)
/-- The object of the computation category denoted by a computation type. -/
@[reducible]
def cty {B : Type} (M : Model V) (base : B → V) : CTy B → M.Obj
  | .ans => M.R
  | .one => M.I
  | .tensor A P => M.cop (vty M base A) (cty M base P)
  | .arr A P => M.pow (vty M base A) (cty M base P)
  | .with_ P Q => M.prod (cty M base P) (cty M base Q)
  | .top => M.top
  | .oplus P Q => M.coprod (cty M base P) (cty M base Q)
  | .empty => M.empty
end

/-- A returner type denotes a copower of `I` by `|S|` (proofs.md §8.4(b)). -/
def retCopow {B : Type} (M : Model V) (base : B → V) :
    (S : RTy B) → Model.Copow M M.I (vty M base S.car) (cty M base S.toC)
  | .ret A => Model.Copow.free M M.I (vty M base A)
  | .oplus S S' => (retCopow M base S).sum (retCopow M base S')
  | .empty => Model.Copow.zero M M.I

/-- A label type denotes a power of `R` by `|L|`: a copower of `I` in the dual model
(proofs.md §8.4(b)). -/
def labCopow {B : Type} (M : Model V) (base : B → V) :
    (L : LTy B) → Model.Copow M.dual M.dual.I (vty M base L.car) (cty M base L.toC)
  | .arr A => Model.Copow.free M.dual M.dual.I (vty M base A)
  | .with_ L L' => (labCopow M base L).sum (labCopow M base L')
  | .top => Model.Copow.zero M.dual M.dual.I

/-- An interpretation of a signature in an Elgot model (proofs.md §8.3).  An effectful
instruction has two interpretations, one for `f(v)` and one for `f(v; t)`. -/
structure Interp (S : Sig) (M : ElgotModel V) where
  base : S.Base → V
  pop (p : S.POp) : vty M.toModel base (ofTy (S.psrc p)) ⟶ vty M.toModel base (ofTy (S.ptrg p))
  /-- `⟦f⟧_d`, an element of `K_d(src(f); trg(f))` -/
  eopD (f : S.EOp) : vty M.toModel base (ofTy (S.esrc f)) ⟶
    M.hom M.I (M.cop (vty M.toModel base (ofTy (S.etrg f))) M.I)
  /-- `⟦f⟧_l`, an element of `K_l(src(f); trg(f))` -/
  eopL (f : S.EOp) : vty M.toModel base (ofTy (S.esrc f)) ⟶
    M.hom (M.pow (vty M.toModel base (ofTy (S.etrg f))) M.R) M.R

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

/-- The object denoted by a value type. -/
abbrev vt (A : VTy S.Base) : V := vty M.toModel I.base A

/-- The object denoted by a computation type. -/
abbrev ct (P : CTy S.Base) : M.Obj := cty M.toModel I.base P

/-- The copower structure of a returner type. -/
abbrev ret (R : RTy S.Base) : Model.Copow M.toModel M.I (I.vt R.car) (I.ct R.toC) :=
  retCopow M.toModel I.base R

/-- The power structure of a label type. -/
abbrev lab (L : LTy S.Base) : Model.Copow M.toModel.dual M.R (I.vt L.car) (I.ct L.toC) :=
  labCopow M.toModel I.base L

/-- The object denoted by a context. -/
@[reducible]
def ctx : Ctx S → V
  | [] => 𝟙_ V
  | A :: Γ => ctx Γ ⊗ I.vt A

/-- The object `Δ̄` denoted by a stoup. -/
@[reducible]
def stp : Stoup S → M.Obj
  | none => M.I
  | some P => I.ct P

/-- A variable denotes a projection. -/
def var : {Γ : Ctx S} → {A : VTy S.Base} → Var Γ A → (I.ctx Γ ⟶ I.vt A)
  | _ :: Γ, _, .z => snd (I.ctx Γ) _
  | B :: Γ, _, .s x => fst (I.ctx Γ) (I.vt B) ≫ var x

@[simp] theorem var_z {Γ : Ctx S} {A : VTy S.Base} :
    I.var (Var.z : Var (A :: Γ) A) = snd _ _ := rfl

@[simp] theorem var_s {Γ : Ctx S} {A B : VTy S.Base} (x : Var Γ A) :
    I.var (Var.s (B := B) x) = fst _ _ ≫ I.var x := rfl

/-- `it(t)` for returner types (proofs.md §8.4). -/
def it (S₁ S₂ : RTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC))) :
    Γ ⟶ M.hom (I.ct S₁.toC) (I.ct S₂.toC) :=
  Model.it M.itD (I.ret S₁) (I.ret S₂) t

/-- `fx(t)` for label types (proofs.md §8.4): `it` in the dual model. -/
def fx (L L' : LTy S.Base) {Γ : V}
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC)) :
    Γ ⟶ M.hom (I.ct L.toC) (I.ct L'.toC) :=
  Model.it (M := M.toModel.dual) M.itL (I.lab L') (I.lab L) t

theorem reidx_it (S₁ S₂ : RTy S.Base) {Γ' Γ : V} (u : Γ' ⟶ Γ)
    (t : Γ ⟶ M.hom (I.ct S₁.toC) (M.coprod (I.ct S₂.toC) (I.ct S₁.toC))) :
    u ≫ I.it S₁ S₂ t = I.it S₁ S₂ (u ≫ t) :=
  Model.reidx_it M.itD (I.ret S₁) (I.ret S₂) u t

theorem reidx_fx (L L' : LTy S.Base) {Γ' Γ : V} (u : Γ' ⟶ Γ)
    (t : Γ ⟶ M.hom (M.prod (I.ct L.toC) (I.ct L'.toC)) (I.ct L'.toC)) :
    u ≫ I.fx L L' t = I.fx L L' (u ≫ t) :=
  Model.reidx_it (M := M.toModel.dual) M.itL (I.lab L') (I.lab L) u t

mutual
/-- `⟦v⟧`: a value denotes a map of `V`. -/
def interpV : {Γ : Ctx S} → {A : VTy S.Base} → Val S Γ A → (I.ctx Γ ⟶ I.vt A)
  | _, _, .var x => I.var x
  | _, _, .unit => toUnit _
  | _, _, .pair v w => lift (interpV v) (interpV w)
  | _, _, .pop p v => interpV v ≫ I.pop p
  | _, _, .inl v => interpV v ≫ Distributive.inl _ _
  | _, _, .inr v => interpV v ≫ Distributive.inr _ _
  | _, _, .llam t => interpC t
  | _, _, .let_ v w => lift (𝟙 _) (interpV v) ≫ interpV w
  | _, _, .letpair v w => lift (𝟙 _) (interpV v) ≫ SSA.Interp.unpair _ _ _ ≫ interpV w
  | _, _, .case v w₁ w₂ => lift (𝟙 _) (interpV v) ≫ Distributive.case (interpV w₁) (interpV w₂)
  | _, _, .abort v => lift (𝟙 _) (interpV v) ≫ Distributive.abort
/-- `⟦t⟧`: a computation denotes a map from `Δ̄` to `⟦P⟧` in context `⟦Γ⟧`. -/
def interpC : {Γ : Ctx S} → {Δ : Stoup S} → {P : CTy S.Base} → Cmp S Γ Δ P →
    (I.ctx Γ ⟶ M.hom (I.stp Δ) (I.ct P))
  | _, _, _, .let_ v t => lift (𝟙 _) (interpV v) ≫ interpC t
  | _, _, _, .letpair v t => lift (𝟙 _) (interpV v) ≫ SSA.Interp.unpair _ _ _ ≫ interpC t
  | _, _, _, .case v t₁ t₂ =>
      lift (𝟙 _) (interpV v) ≫ Distributive.case (interpC t₁) (interpC t₂)
  | _, _, _, .abort v => lift (𝟙 _) (interpV v) ≫ Distributive.abort
  | _, _, _, .stoup => toUnit _ ≫ M.id _
  | _, _, _, .lapp v t => M.comp (interpC t) (interpV v)
  | _, _, _, .slet t u => M.comp (interpC t) (interpC u)
  | _, _, _, .star => toUnit _ ≫ M.id _
  | _, _, _, .letstar t u => M.comp (interpC t) (interpC u)
  | _, _, _, .tens v t => M.comp (interpC t) (interpV v ≫ M.inn _ _)
  | _, _, _, .lettens t u => M.comp (interpC t) (M.cocur (interpC u))
  | _, _, _, .lam t => M.cur (interpC t)
  | _, _, _, .app t v => M.comp (interpC t) (interpV v ≫ M.ev _ _)
  | _, _, _, .pair t u => M.pair (interpC t) (interpC u)
  | _, _, _, .fst t => M.comp (interpC t) (toUnit _ ≫ M.pfst _ _)
  | _, _, _, .snd t => M.comp (interpC t) (toUnit _ ≫ M.psnd _ _)
  | _, _, _, .top => toUnit _ ≫ M.bang _
  | _, _, _, .inl t => M.comp (interpC t) (toUnit _ ≫ M.cinl _ _)
  | _, _, _, .inr t => M.comp (interpC t) (toUnit _ ≫ M.cinr _ _)
  | _, _, _, .match_ t u₁ u₂ => M.comp (interpC t) (M.copair (interpC u₁) (interpC u₂))
  | _, _, _, .absurd t => M.comp (interpC t) (toUnit _ ≫ M.init _)
  | _, _, _, .opd f v => interpV v ≫ I.eopD f
  | _, _, _, .opl f v t => M.comp (interpC t) (interpV v ≫ I.eopL f)
  | _, _, _, .iter (S₁ := S₁) (S₂ := S₂) s t => M.comp (interpC s) (I.it S₁ S₂ (interpC t))
  | _, _, _, .fix (L := L) (M := L') s t => M.comp (interpC s) (I.fx L L' (interpC t))
end

/-! ## Renamings and substitutions denote maps of contexts -/

/-- The map of contexts denoted by a renaming. -/
def ren {Γ' : Ctx S} : {Γ : Ctx S} → Ren Γ Γ' → (I.ctx Γ' ⟶ I.ctx Γ)
  | [], _ => toUnit _
  | _ :: _, ρ => lift (ren fun _ x => ρ (.s x)) (I.var (ρ .z))

/-- The map of contexts denoted by a substitution. -/
def subst {Γ' : Ctx S} : {Γ : Ctx S} → Subst Γ Γ' → (I.ctx Γ' ⟶ I.ctx Γ)
  | [], _ => toUnit _
  | _ :: _, σ => lift (subst fun _ x => σ (.s x)) (I.interpV (σ .z))

end Interp

end EEC

end SSA
