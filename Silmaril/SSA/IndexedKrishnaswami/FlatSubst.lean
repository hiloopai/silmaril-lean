module

public import Silmaril.SSA.IndexedKrishnaswami.Regions

/-! # Flat block substitution by ordinary SSA values -/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

/-- Ordinary SSA disallows substitution of a general computation into an
atom. A replacement must have precisely the original variable's type. -/
def AtomSubst (d : Dialect) (Γ Ξ : Ctx S) :=
  ∀ ⦃A : S.Ty⦄, Var Γ A → Atom d S Ξ A

def AtomSubst.lift {Γ Ξ : Ctx S} {A : S.Ty} (σ : AtomSubst d Γ Ξ) :
    AtomSubst d (A :: Γ) (A :: Ξ)
  | _, .z => .var .z
  | _, .s x => Atom.quote d ((σ x).expand.ren Ren.wk)

def AtomSubst.toSubst {Γ Ξ : Ctx S} (σ : AtomSubst d Γ Ξ) : Subst Γ Ξ :=
  fun _ x => (σ x).expand.tm

def Atom.subst {Γ Ξ : Ctx S} {A : S.Ty} (σ : AtomSubst d Γ Ξ) : Atom d S Γ A → Atom d S Ξ A
  | .var x => σ x
  | .tuple f A x => .tuple f A (fun i => (x i).subst σ)
  | .tag f A i x => .tag f A i (x.subst σ)

def Exit.subst {Γ Ξ J : Ctx S} (σ : AtomSubst d Γ Ξ) : Exit d S Γ J → Exit d S Ξ J
  | .br x v => .br x (v.subst σ)
  | .cases f A v k => .cases f A (v.subst σ) (fun i => (k i).subst σ.lift)

/-- The output telescope and jump interface are unchanged. -/
def Block.subst {Γ Ξ Δ J : Ctx S} (σ : AtomSubst d Γ Ξ) : Block d S Γ Δ J → Block d S Ξ Δ J
  | .end_ t => .end_ (t.subst σ)
  | .let_ v b => .let_ (v.subst σ) (b.subst σ.lift)
  | .pop p v b => .pop p (v.subst σ) (b.subst σ.lift)
  | .eop f v b => .eop f (v.subst σ) (b.subst σ.lift)
  | .letpair v b => .letpair (v.subst σ) (b.subst σ.lift.lift)

end SSA.Indexed
