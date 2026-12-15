module

public import Silmaril.SSA.IndexedKrishnaswami.TreeOps

/-!
# Ordered extension of Neel Krishnaswami's `lean/SSA/Lex/Syntax.lean`

The non-indexed constructors and their binding rules are adapted from
*ssa-v2*. See `NOTICES/KrishnaswamiSSA`. Expansion and quotation are new.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

inductive Region (d : Dialect) (S : Sig) : Ctx S → Ctx S → Type
  | br {Γ L : Ctx S} {A : S.Ty} : Var L A → Expr d S .pure Γ A → Region d S Γ L
  | let_ {ε : Eff} {Γ L : Ctx S} {A : S.Ty} : Expr d S ε Γ A → Region d S (A :: Γ) L → Region d S Γ L
  | letpair {ε : Eff} {Γ L : Ctx S} {A B : S.Ty} :
      Expr d S ε Γ (.prod A B) → Region d S (B :: A :: Γ) L → Region d S Γ L
  | wh {Γ L : Ctx S} (N : Ctx S) :
      Region d S Γ (N ++ L) → (∀ ⦃A : S.Ty⦄, Var N A → Region d S (A :: Γ) (N ++ L)) → Region d S Γ L
  | cases {ε : Eff} {Γ L : Ctx S} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Expr d S ε Γ (sum.fold X) →
      (∀ i, Region d S (X i :: Γ) L) → Region d S Γ L

def Region.expand {Γ L : Ctx S} :
    Region d S Γ L → Rgn S Γ L
  | .br x v => .br x v.expand
  | .let_ v t => .let_ v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand
  | .wh N t W => .wh N t.expand (fun _ i => (W i).expand)
  | .cases _ A v k => Lex.cases A v.expand (fun i => (k i).expand)

def Region.quote (d : Dialect) {Γ L : Ctx S} :
    Rgn S Γ L → Region d S Γ L
  | .br x v => .br x (Expr.quote d v)
  | .let_ v t => .let_ (Expr.quote d v) (Region.quote d t)
  | .letpair v t => .letpair (Expr.quote d v) (Region.quote d t)
  | .case v t u =>
      .cases d.pair (two _ _) (Expr.quote d v) (Fin.cases (Region.quote d t) (fun _ => Region.quote d u))
  | .wh N t W => .wh N (Region.quote d t) (fun _ i => Region.quote d (W i))

end SSA.Indexed
