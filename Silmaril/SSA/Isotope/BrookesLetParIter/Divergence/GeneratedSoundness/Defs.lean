module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

/-! # Rule obligations for generated equivalence on canonical SC machines -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness

open Parallel LetIter.ProofRelevant.Semantics LetParIter

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
variable {n : Nat} {β : BoundCtx SCType n}
variable {a b : LetParIter.Tm ν Instr n} {A : SCType}

/-- Relations between entry machines with the same result type and possibly
different control types. -/
abbrev LoweredRelation := {X : Type} → Lowered X → Lowered X → Prop

/-- Interpret a relation at the canonical lowerings of two typed endpoints. -/
def Related (R : LoweredRelation) (γ : CtxDen Γ) (ρ : BoundDen β)
    (da : Derivation Instr Γ β a A) (db : Derivation Instr Γ β b A) : Prop :=
  R (lower da γ ρ) (lower db γ ρ)

set_option backward.isDefEq.respectTransparency false in
/-- The local premises of the generated-equivalence induction. Context rules
consume semantic hypotheses at immediate subderivations. Binder hypotheses
range over the values that may be supplied to the body. -/
structure Rules (R : LoweredRelation) (Γ : Ctx ν SCType) : Prop where
  equivalence (X : Type) : Equivalence (@R X)
  native {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {a b : LetIter.LocallyNameless.Tm ν Instr n}
      (da : LetIter.LocallyNameless.Derivation Instr Γ β a A)
      (db : LetIter.LocallyNameless.Derivation Instr Γ β b A) :
      LetIter.ProofRelevant.LocallyNameless.TypedEquiv.Related (⊥ : Bool) Γ
        (nativeTyping da) (nativeTyping db) →
      Related R γ ρ (derivation da) (derivation db)
  rename {n k : Nat} {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ}
      (r : BoundCtx.Renaming β δ) (da : Derivation Instr Γ β a A)
      (db : Derivation Instr Γ β b A) {η : BoundDen δ} :
      (∀ ξ : BoundDen β, Related R γ ξ da db) →
      Related R γ η (Typing.rename r da) (Typing.rename r db)
  bsubst {n k : Nat} {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ}
      {σ : Fin n → LetParIter.Tm ν Instr k} (s : Subst (Γ := Γ) β δ σ)
      (hs : ∀ i, Pure (⊥ : Bool) (σ i)) (da : Derivation Instr Γ β a A)
      (db : Derivation Instr Γ β b A) {η : BoundDen δ} :
      (∀ ξ : BoundDen β, Related R γ ξ da db) →
      Related R γ η (Typing.bsubst s da) (Typing.bsubst s db)
  op {n : Nat} {β : BoundCtx SCType n}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {f : Instr} {da : Derivation Instr Γ β a (instrSrc f)}
      {db : Derivation Instr Γ β b (instrSrc f)} :
      Related R γ ρ da db → Related R γ ρ (.op (f := f) da) (.op db)
  let₁ {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a a' : LetParIter.Tm ν Instr n}
      {f f' : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a A} {da' : Derivation Instr Γ β a' A}
      {df : Derivation Instr Γ (.snoc β A) f B}
      {df' : Derivation Instr Γ (.snoc β A) f' B} :
      Related R γ ρ da da' →
      (∀ x : value A, Related (β := .snoc β A) R γ (ρ, x) df df') →
      Related R γ ρ (.let₁ da df) (.let₁ da' df')
  pair {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a a' b b' : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a A} {da' : Derivation Instr Γ β a' A}
      {db : Derivation Instr Γ β b B} {db' : Derivation Instr Γ β b' B} :
      Related R γ ρ da da' → Related R γ ρ db db' →
      Related R γ ρ (.pair da db) (.pair da' db')
  let₂ {n : Nat} {β : BoundCtx SCType n} {A B C : SCType}
      {a a' : LetParIter.Tm ν Instr n}
      {j j' : LetParIter.Tm ν Instr (n + 2)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a (product A B)}
      {da' : Derivation Instr Γ β a' (product A B)}
      {dj : Derivation Instr Γ (.snoc (.snoc β A) B) j C}
      {dj' : Derivation Instr Γ (.snoc (.snoc β A) B) j' C} :
      Related R γ ρ da da' →
      (∀ (x : value A) (y : value B),
        Related (β := .snoc (.snoc β A) B) R γ ((ρ, x), y) dj dj') →
      Related R γ ρ (.let₂ da dj) (.let₂ da' dj')
  inl {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a A} {db : Derivation Instr Γ β b A} :
      Related R γ ρ da db →
      Related R γ ρ (.inl (h := hasCase) (B := B) da) (.inl db)
  inr {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a B} {db : Derivation Instr Γ β b B} :
      Related R γ ρ da db →
      Related R γ ρ (.inr (h := hasCase) (A := A) da) (.inr db)
  case {n : Nat} {β : BoundCtx SCType n} {A B C : SCType}
      {e e' : LetParIter.Tm ν Instr n}
      {l l' r r' : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {de : Derivation Instr Γ β e (coprod A B)}
      {de' : Derivation Instr Γ β e' (coprod A B)}
      {dl : Derivation Instr Γ (.snoc β A) l C} {dl' : Derivation Instr Γ (.snoc β A) l' C}
      {dr : Derivation Instr Γ (.snoc β B) r C} {dr' : Derivation Instr Γ (.snoc β B) r' C} :
      Related R γ ρ de de' →
      (∀ x : value A, Related (β := .snoc β A) R γ (ρ, x) dl dl') →
      (∀ y : value B, Related (β := .snoc β B) R γ (ρ, y) dr dr') →
      Related R γ ρ (.case (h := hasCase) de dl dr) (.case (h := hasCase) de' dl' dr')
  abort {n : Nat} {β : BoundCtx SCType n} {C : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a empty} {db : Derivation Instr Γ β b empty} :
      Related R γ ρ da db →
      Related R γ ρ (.abort (h := hasCase) (C := C) da) (.abort (h := hasCase) db)
  iter {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a a' : LetParIter.Tm ν Instr n}
      {f f' : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a A} {da' : Derivation Instr Γ β a' A}
      {df : Derivation Instr Γ (.snoc β A) f (coprod B A)}
      {df' : Derivation Instr Γ (.snoc β A) f' (coprod B A)} :
      Related R γ ρ da da' →
      (∀ x : value A, Related (β := .snoc β A) R γ (ρ, x) df df') →
      Related R γ ρ (.iter (h := rfl) da df) (.iter (h := rfl) da' df')
  par {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a a' b b' : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      {da : Derivation Instr Γ β a A} {da' : Derivation Instr Γ β a' A}
      {db : Derivation Instr Γ β b B} {db' : Derivation Instr Γ β b' B} :
      Related R γ ρ da da' → Related R γ ρ db db' →
      Related R γ ρ (.par da db) (.par da' db')
  swap {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) (db : Derivation Instr Γ β b B) :
      Related R γ ρ (Typing.swap (.par da db)) (.par db da)
  assoc {n : Nat} {β : BoundCtx SCType n} {A B C : SCType}
      {a b c : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) (db : Derivation Instr Γ β b B)
      (dc : Derivation Instr Γ β c C) :
      Related R γ ρ (Typing.assoc (.par (.par da db) dc)) (.par da (.par db dc))
  purePair {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (ha : Pure (⊥ : Bool) a) (hb : Pure (⊥ : Bool) b)
      (da : Derivation Instr Γ β a A) (db : Derivation Instr Γ β b B) :
      Related R γ ρ (.par da db) (.pair da db)
  unitLeft {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {a : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) :
      Related R γ ρ (Typing.dropLeft (.par .unit da)) da
  unitRight {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {a : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) :
      Related R γ ρ (Typing.dropRight (.par da .unit)) da
  map {n : Nat} {β : BoundCtx SCType n} {A B C D : SCType}
      {a b : LetParIter.Tm ν Instr n}
      {f g : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) (db : Derivation Instr Γ β b B)
      (df : Derivation Instr Γ (.snoc β A) f C) (dg : Derivation Instr Γ (.snoc β B) g D)
      (hf : Pure (⊥ : Bool) f) (hg : Pure (⊥ : Bool) g) :
      Related R γ ρ (.par (.let₁ da df) (.let₁ db dg))
        (.let₂ (.par da db) (.pair (Typing.leftResult df) (Typing.underBinder dg)))
  parCaseLeft {n : Nat} {β : BoundCtx SCType n} {A B C D : SCType}
      {e p : LetParIter.Tm ν Instr n}
      {l r : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (de : Derivation Instr Γ β e (coprod A B)) (he : Pure (⊥ : Bool) e)
      (dl : Derivation Instr Γ (.snoc β A) l C) (dr : Derivation Instr Γ (.snoc β B) r C)
      (dp : Derivation Instr Γ β p D) :
      Related R γ ρ (.par (.case (h := hasCase) de dl dr) dp)
        (.case (h := hasCase) de (.par dl (Typing.lift dp)) (.par dr (Typing.lift dp)))
  parCaseRight {n : Nat} {β : BoundCtx SCType n} {A B C D : SCType}
      {e p : LetParIter.Tm ν Instr n}
      {l r : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (de : Derivation Instr Γ β e (coprod A B)) (he : Pure (⊥ : Bool) e)
      (dl : Derivation Instr Γ (.snoc β A) l C) (dr : Derivation Instr Γ (.snoc β B) r C)
      (dp : Derivation Instr Γ β p D) :
      Related R γ ρ (.par dp (.case (h := hasCase) de dl dr))
        (.case (h := hasCase) de (.par (Typing.lift dp) dl) (.par (Typing.lift dp) dr))
  letBeta {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a : LetParIter.Tm ν Instr n}
      {f : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) (df : Derivation Instr Γ (.snoc β A) f B)
      (ha : Pure (⊥ : Bool) a) :
      Related R γ ρ (.let₁ da df) (Typing.instantiate df da)
  letEta {n : Nat} {β : BoundCtx SCType n} {A : SCType}
      {a : LetParIter.Tm ν Instr n}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A) :
      Related R γ ρ (.let₁ da Typing.newest) da
  iterFixpoint {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a : LetParIter.Tm ν Instr n}
      {f : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A)
      (df : Derivation Instr Γ (.snoc β A) f (coprod B A)) :
      Related R γ ρ (.iter (h := rfl) da df)
        (.let₁ da (.case (h := hasCase) df Typing.newest
          (.iter (h := rfl) Typing.newest (Typing.underBinder (Typing.underBinder df)))))
  iterUniformity {n : Nat} {β : BoundCtx SCType n} {A A' B : SCType}
      {a : LetParIter.Tm ν Instr n}
      {h f f' : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A)
      (dh : Derivation Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
      (df : Derivation Instr Γ (.snoc β A) f (coprod B A))
      (df' : Derivation Instr Γ (.snoc β A') f' (coprod B A')) :
      (∀ x : value A, Related (β := .snoc β A) R γ (ρ, x) (Typing.uniformityLeft df dh)
        (Typing.uniformityRight df' dh)) →
      Related R γ ρ (.iter (h := rfl) da df) (.iter (h := rfl) (.let₁ da dh) df')
  iterBind {n : Nat} {β : BoundCtx SCType n} {A B : SCType}
      {a : LetParIter.Tm ν Instr n}
      {f : LetParIter.Tm ν Instr (n + 1)}
      {γ : CtxDen Γ} {ρ : BoundDen β}
      (da : Derivation Instr Γ β a A)
      (df : Derivation Instr Γ (.snoc β A) f (coprod B A)) :
      Related R γ ρ (.iter (h := rfl) da df)
        (.let₁ da (.iter (h := rfl) Typing.newest (Typing.underBinder df)))

/-- The finite projection compares completed open words and typed results. -/
def CompletedEq : LoweredRelation :=
  fun p q => p.completed = q.completed

end Silmaril.Isotope.BrookesLetParIter.Divergence.GeneratedSoundness
