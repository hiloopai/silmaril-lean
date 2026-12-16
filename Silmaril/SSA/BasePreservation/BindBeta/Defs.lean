module

public import Silmaril.SSA.BasePreservation.AddressTest.Thms
public import Silmaril.SSA.BasePreservation.RootBeta.Thms

/-! # Introducing a value binder by reindexing a region

New S7 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.BindBeta
open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Redirect exactly one old variable to the new formal parameter. -/
def aliasVar : {Γ : Ctx sig} → {A B : sig.Ty} → Var Γ A → Var Γ B → Var (A :: Γ) B
  | _, _, _, .z, .z => .z
  | _, _, _, .z, .s y => .s (.s y)
  | _, _, _, .s _, .z => .s .z
  | _, _, _, .s x, .s y => Ren.wk.lift (aliasVar x y)

def aliasSubst {A : sig.Ty} (x : Var Γ A) : Subst Γ (A :: Γ) :=
  fun _ y => .var (aliasVar x y)

/-- Choose a substitution into the open body. Plugging in the arguments
must recover each variable, syntactically. Reindex the entire region,
including the predicates written into its ghost instructions. -/
inductive Insert (r : RTm (model N) Γ l .reg) : RTm (model N) Γ l .reg → Prop
  | let_ {A} (v : Tm sig .pure Γ A) (σ : Subst Γ (A :: Γ)) :
      σ.comp ((Subst.id Γ).cons v) = Subst.id Γ → Insert r (.let_ v (r.subst σ))
  | arrow {A} (v : Tm sig .pure Γ A) (σ : Subst Γ (A :: Γ)) :
      σ.comp ((Subst.id Γ).cons v) = Subst.id Γ → Insert r (.app (.lam (r.subst σ)) v)
  | pair {A B} (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B) (σ : Subst Γ (B :: A :: Γ)) :
      σ.comp (((Subst.id Γ).cons v).cons w) = Subst.id Γ →
      Insert r (.letpair (.pair v w) (r.subst σ))
  | inl {A B} (v : Tm sig .pure Γ A) (σ : Subst Γ (A :: Γ)) (s : RTm (model N) (B :: Γ) l .reg) :
      σ.comp ((Subst.id Γ).cons v) = Subst.id Γ → Insert r (.case (.inl v) (r.subst σ) s)
  | inr {A B} (v : Tm sig .pure Γ B) (σ : Subst Γ (B :: Γ)) (s : RTm (model N) (A :: Γ) l .reg) :
      σ.comp ((Subst.id Γ).cons v) = Subst.id Γ → Insert r (.case (.inr v) s (r.subst σ))

/-- Insert binders in disjoint positions below any number of parallel nodes. -/
inductive ThroughPar : {Γ : Ctx sig} → {l : sig.LTy} →
    RTm (model N) Γ l .reg → RTm (model N) Γ l .reg → Prop
  | same {Γ : Ctx sig} {l : sig.LTy} (r : RTm (model N) Γ l .reg) : ThroughPar r r
  | insert {Γ : Ctx sig} {l : sig.LTy} {r s : RTm (model N) Γ l .reg} : Insert r s → ThroughPar r s
  | par {Γ : Ctx sig} {l : sig.LTy} {A B : sig.Ty}
      {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
      {t t' : RTm (model N) (B :: A :: Γ) l .reg} :
      ThroughPar x x' → ThroughPar y y' → ThroughPar t t' → ThroughPar (.par x y t) (.par x' y' t')

end SSA.BasePreservation.BindBeta
