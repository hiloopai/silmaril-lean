module

public import Silmaril.SSA.IndexedKrishnaswami.Iter

/-!
# Ordered extension of Neel Krishnaswami's `lean/SSA/Lab/Syntax.lean`

The non-indexed constructors and their binding rules are adapted from
*ssa-v2*. See `NOTICES/KrishnaswamiSSA`. Expansion and quotation are new.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

inductive Control (d : Dialect) (S : Sig) : Ctx S → S.LTy → S.CTy → Type
  | stoup {Γ : Ctx S} {L : S.LTy} : Control d S Γ L (.lab L)
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Control d S (A :: Γ) L .reg → Control d S Γ L (.lab (.arr A))
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      Control d S Γ L (.lab L') → Control d S Γ (.prod L' M) (.lab M) → Control d S Γ L (.lab M)
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Control d S Γ L (.lab (.arr A)) → Expr d S .pure Γ A → Control d S Γ L .reg
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Expr d S .pure Γ A → Control d S (A :: Γ) L .reg → Control d S Γ L .reg
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Expr d S .pure Γ (S.esrc f) → Control d S (S.etrg f :: Γ) L .reg → Control d S Γ L .reg
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Expr d S .pure Γ (.prod A B) → Control d S (B :: A :: Γ) L .reg → Control d S Γ L .reg
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      Control d S Γ L (.lab M) → Control d S Γ M P → Control d S Γ L P
  | tuple {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) :
      (∀ i, Control d S Γ L (.lab (A i))) → Control d S Γ L (.lab (labels.fold A))
  | get {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) (i : Fin n) :
      Control d S Γ L (.lab (labels.fold A)) → Control d S Γ L (.lab (A i))
  | cases {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Expr d S .pure Γ (sum.fold X) →
      (∀ i, Control d S (X i :: Γ) L .reg) → Control d S Γ L .reg

def Control.expand {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    Control d S Γ L P → LTm S Γ L P
  | .stoup => .stoup
  | .lam t => .lam t.expand
  | .fix t u => .fix t.expand u.expand
  | .app t v => .app t.expand v.expand
  | .let_ v t => .let_ v.expand t.expand
  | .op f v t => .op f v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand
  | .slet t u => .slet t.expand u.expand
  | .tuple _ A xs => Lab.tuple A (fun i => (xs i).expand)
  | .get _ A i t => Lab.get A i t.expand
  | .cases _ A v k => Lab.cases A v.expand (fun i => (k i).expand)

def Control.quote (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    LTm S Γ L P → Control d S Γ L P
  | .stoup => .stoup
  | .fst t => .get d.pair (two _ _) 0 (Control.quote d t)
  | .snd t => .get d.pair (two _ _) 1 (Control.quote d t)
  | .pair t u => .tuple d.pair (two _ _) (Fin.cases (Control.quote d t) (fun _ => Control.quote d u))
  | .top => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .lam t => .lam (Control.quote d t)
  | .fix t u => .fix (Control.quote d t) (Control.quote d u)
  | .app t v => .app (Control.quote d t) (Expr.quote d v)
  | .let_ v t => .let_ (Expr.quote d v) (Control.quote d t)
  | .op f v t => .op f (Expr.quote d v) (Control.quote d t)
  | .letpair v t => .letpair (Expr.quote d v) (Control.quote d t)
  | .case v t u =>
      .cases d.pair (two _ _) (Expr.quote d v) (Fin.cases (Control.quote d t) (fun _ => Control.quote d u))
  | .abort v => .cases d.nil Fin.elim0 (Expr.quote d v) (fun i => Fin.elim0 i)
  | .slet t u => .slet (Control.quote d t) (Control.quote d u)

end SSA.Indexed
