module

public import Silmaril.SSA.IndexedKrishnaswami.Operations

/-!
# Ordered extension of Neel Krishnaswami's `lean/SSA/Iter/Syntax.lean`

The non-indexed constructors and their binding rules are adapted from
*ssa-v2*. See `NOTICES/KrishnaswamiSSA`. Expansion and quotation are new.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

inductive Expr (d : Dialect) (S : Sig) : Eff → Ctx S → S.Ty → Type
  | var {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Var Γ A → Expr d S ε Γ A
  | pop {ε : Eff} {Γ : Ctx S} (p : S.POp) : Expr d S ε Γ (S.psrc p) → Expr d S ε Γ (S.ptrg p)
  | eop {Γ : Ctx S} (f : S.EOp) : Expr d S .imp Γ (S.esrc f) → Expr d S .imp Γ (S.etrg f)
  | let_ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} : Expr d S ε Γ A → Expr d S ε (A :: Γ) B → Expr d S ε Γ B
  | letpair {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} :
      Expr d S ε Γ (.prod A B) → Expr d S ε (B :: A :: Γ) C → Expr d S ε Γ C
  | iter {Γ : Ctx S} {A B : S.Ty} :
      Expr d S .imp Γ A → Expr d S .imp (A :: Γ) (.sum B A) → Expr d S .imp Γ B
  | tuple {ε : Eff} {Γ : Ctx S} {n : Nat} (f : Form d n) (A : Fin n → S.Ty) :
      (∀ i, Expr d S ε Γ (A i)) → Expr d S ε Γ (product.fold A)
  | get {ε : Eff} {Γ : Ctx S} {n : Nat} (f : Form d n) (A : Fin n → S.Ty) (i : Fin n) :
      Expr d S ε Γ (product.fold A) → Expr d S ε Γ (A i)
  | tag {ε : Eff} {Γ : Ctx S} {n : Nat} (f : Form d n) (A : Fin n → S.Ty) (i : Fin n) :
      Expr d S ε Γ (A i) → Expr d S ε Γ (sum.fold A)
  | cases {ε : Eff} {Γ : Ctx S} {A : S.Ty} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Expr d S ε Γ (sum.fold X) →
      (∀ i, Expr d S ε (X i :: Γ) A) → Expr d S ε Γ A

def Expr.expand {ε : Eff} {Γ : Ctx S} {A : S.Ty} :
    Expr d S ε Γ A → Tm S ε Γ A
  | .var x => .var x
  | .pop p t => .pop p t.expand
  | .eop f t => .eop f t.expand
  | .let_ t u => .let_ t.expand u.expand
  | .letpair t u => .letpair t.expand u.expand
  | .iter t u => .iter t.expand u.expand
  | .tuple _ A xs => Iter.tuple A (fun i => (xs i).expand)
  | .get _ A i t => Iter.get A i t.expand
  | .tag _ A i t => Iter.inj A i t.expand
  | .cases _ A v k => Iter.cases A v.expand (fun i => (k i).expand)

def Expr.quote (d : Dialect) {ε : Eff} {Γ : Ctx S} {A : S.Ty} :
    Tm S ε Γ A → Expr d S ε Γ A
  | .var x => .var x
  | .pop p t => .pop p (Expr.quote d t)
  | .eop f t => .eop f (Expr.quote d t)
  | .let_ t u => .let_ (Expr.quote d t) (Expr.quote d u)
  | .unit => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .pair t u => .tuple d.pair (two _ _) (both (Expr.quote d t) (Expr.quote d u))
  | .letpair t u => .letpair (Expr.quote d t) (Expr.quote d u)
  | .inl t => .tag d.pair (two _ _) 0 (Expr.quote d t)
  | .inr t => .tag d.pair (two _ _) 1 (Expr.quote d t)
  | .case t u w =>
      .cases d.pair (two _ _) (Expr.quote d t) (Fin.cases (Expr.quote d u) (fun _ => Expr.quote d w))
  | .abort t => .cases d.nil Fin.elim0 (Expr.quote d t) (fun i => Fin.elim0 i)
  | .iter t u => .iter (Expr.quote d t) (Expr.quote d u)

end SSA.Indexed
