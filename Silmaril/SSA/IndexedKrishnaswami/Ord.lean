module

public import Silmaril.SSA.IndexedKrishnaswami.FlatOps

/-!
# Ordered extension of Neel Krishnaswami's `lean/SSA/Ord/Syntax.lean`

The non-indexed constructors and their binding rules are adapted from
*ssa-v2*. See `NOTICES/KrishnaswamiSSA`. Expansion and quotation are new.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

inductive Atom (d : Dialect) (S : Sig) : Ctx S → S.Ty → Type
  | var {Γ : Ctx S} {A : S.Ty} : Var Γ A → Atom d S Γ A
  | tuple {Γ : Ctx S} {n : Nat} (f : Form d n) (A : Fin n → S.Ty) :
      (∀ i, Atom d S Γ (A i)) → Atom d S Γ (product.fold A)
  | tag {Γ : Ctx S} {n : Nat} (f : Form d n) (A : Fin n → S.Ty) (i : Fin n) :
      Atom d S Γ (A i) → Atom d S Γ (sum.fold A)

inductive Exit (d : Dialect) (S : Sig) : Ctx S → Ctx S → Type
  | br {Γ J : Ctx S} {A : S.Ty} : Var J A → Atom d S Γ A → Exit d S Γ J
  | cases {Γ J : Ctx S} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Atom d S Γ (sum.fold X) →
      (∀ i, Exit d S (X i :: Γ) J) → Exit d S Γ J

inductive Block (d : Dialect) (S : Sig) : Ctx S → Ctx S → Ctx S → Type
  | end_ {Γ J : Ctx S} : Exit d S Γ J → Block d S Γ [] J
  | let_ {Γ Δ J : Ctx S} {A : S.Ty} : Atom d S Γ A → Block d S (A :: Γ) Δ J → Block d S Γ (A :: Δ) J
  | pop {Γ Δ J : Ctx S} (p : S.POp) :
      Atom d S Γ (S.psrc p) → Block d S (S.ptrg p :: Γ) Δ J → Block d S Γ (S.ptrg p :: Δ) J
  | eop {Γ Δ J : Ctx S} (f : S.EOp) :
      Atom d S Γ (S.esrc f) → Block d S (S.etrg f :: Γ) Δ J → Block d S Γ (S.etrg f :: Δ) J
  | letpair {Γ Δ J : Ctx S} {A B : S.Ty} :
      Atom d S Γ (.prod A B) → Block d S (B :: A :: Γ) Δ J → Block d S Γ (A :: B :: Δ) J

def Atom.expand {Γ : Ctx S} {A : S.Ty} :
    Atom d S Γ A → SSA.Ord.Val S Γ A
  | .var x => .var x
  | .tuple _ A xs => Ord.tuple A (fun i => (xs i).expand)
  | .tag _ A i t => Ord.inj A i t.expand

def Exit.expand {Γ J : Ctx S} :
    Exit d S Γ J → SSA.Ord.Tmr S Γ J
  | .br x v => .br x v.expand
  | .cases _ A v k => Ord.cases A v.expand (fun i => (k i).expand)

def Block.expand {Γ Δ J : Ctx S} :
    Block d S Γ Δ J → SSA.Ord.Blk S Γ Δ J
  | .end_ b => .end_ b.expand
  | .let_ v t => .let_ v.expand t.expand
  | .pop p v t => .pop p v.expand t.expand
  | .eop f v t => .eop f v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand

def Atom.quote (d : Dialect) {Γ : Ctx S} {A : S.Ty} :
    SSA.Ord.Val S Γ A → Atom d S Γ A
  | .var x => .var x
  | .unit => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .pair v w => .tuple d.pair (two _ _) (both (Atom.quote d v) (Atom.quote d w))
  | .inl v => .tag d.pair (two _ _) 0 (Atom.quote d v)
  | .inr v => .tag d.pair (two _ _) 1 (Atom.quote d v)

def Exit.quote (d : Dialect) {Γ J : Ctx S} :
    SSA.Ord.Tmr S Γ J → Exit d S Γ J
  | .br x v => .br x (Atom.quote d v)
  | .case v t u =>
      .cases d.pair (two _ _) (Atom.quote d v) (Fin.cases (Exit.quote d t) (fun _ => Exit.quote d u))
  | .abort v => .cases d.nil Fin.elim0 (Atom.quote d v) (fun i => Fin.elim0 i)

def Block.quote (d : Dialect) {Γ Δ J : Ctx S} :
    SSA.Ord.Blk S Γ Δ J → Block d S Γ Δ J
  | .end_ b => .end_ (Exit.quote d b)
  | .let_ v t => .let_ (Atom.quote d v) (Block.quote d t)
  | .pop p v t => .pop p (Atom.quote d v) (Block.quote d t)
  | .eop f v t => .eop f (Atom.quote d v) (Block.quote d t)
  | .letpair v t => .letpair (Atom.quote d v) (Block.quote d t)

end SSA.Indexed
