module

public import Silmaril.SSA.IndexedKrishnaswami.Iter
public import Silmaril.SSA.Krishnaswami.Conc.Subst.Thms

/-!
# Indexed control with refinement assertions or thread annotations

Neel Krishnaswami, *ssa-v2*, `lean/SSA/{Ref,Conc}/Term.lean`.
See `NOTICES/KrishnaswamiSSA`. The ordered extension follows
`SSA.Indexed.Control`. A residual case binder is inserted below the payload.
Stoups, value contexts and annotations retain their native types.
-/

@[expose] public section

namespace SSA.Indexed

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {d : Dialect}

namespace RArity

variable {Γ : Ctx S} {l : S.LTy} {n : Nat}

def tuple (A : Fin n → S.LTy) (x : ∀ i, RTm I Γ l (.lab (A i))) :
    RTm I Γ l (.lab (labels.fold A)) :=
  labels.pack (P := fun a => RTm I Γ l (.lab a)) .top RTm.pair A x

def get (A : Fin n → S.LTy) (i : Fin n) (x : RTm I Γ l (.lab (labels.fold A))) :
    RTm I Γ l (.lab (A i)) :=
  labels.pick (P := fun a => RTm I Γ l (.lab a)) RTm.fst RTm.snd A i x

def arms {a b : S.Ty} (x : RTm I (a :: Γ) l .reg) (y : RTm I (b :: Γ) l .reg) :
    RTm I (.sum a b :: Γ) l .reg :=
  .case (.var .z) (x.subst Subst.wk.lift) (y.subst Subst.wk.lift)

def cases (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : ∀ i, RTm I (A i :: Γ) l .reg) : RTm I Γ l .reg :=
  sum.switch (Q := fun a => RTm I (a :: Γ) l .reg) RTm.abort RTm.let_ RTm.case
    (.abort (.var .z)) arms A v k

end RArity

inductive RControl (d : Dialect) (I : Model 𝔸 S W) : Ctx S → S.LTy → S.CTy → Type
  | stoup {Γ : Ctx S} {L : S.LTy} : RControl d I Γ L (.lab L)
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      RControl d I (A :: Γ) L .reg → RControl d I Γ L (.lab (.arr A))
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      RControl d I Γ L (.lab L') → RControl d I Γ (.prod L' M) (.lab M) → RControl d I Γ L (.lab M)
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      RControl d I Γ L (.lab (.arr A)) → Expr d S .pure Γ A → RControl d I Γ L .reg
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Expr d S .pure Γ A → RControl d I (A :: Γ) L .reg → RControl d I Γ L .reg
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Expr d S .pure Γ (S.esrc f) → RControl d I (S.etrg f :: Γ) L .reg → RControl d I Γ L .reg
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Expr d S .pure Γ (.prod A B) → RControl d I (B :: A :: Γ) L .reg → RControl d I Γ L .reg
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      RControl d I Γ L (.lab M) → RControl d I Γ M P → RControl d I Γ L P
  | tuple {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) :
      (∀ i, RControl d I Γ L (.lab (A i))) → RControl d I Γ L (.lab (labels.fold A))
  | get {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) (i : Fin n) :
      RControl d I Γ L (.lab (labels.fold A)) → RControl d I Γ L (.lab (A i))
  | cases {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Expr d S .pure Γ (sum.fold X) →
      (∀ i, RControl d I (X i :: Γ) L .reg) → RControl d I Γ L .reg
  /-- `let y = inhale (y : A. P); r` -/
  | inhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RControl d I (A :: Γ) L .reg → RControl d I Γ L .reg
  /-- `let y = exhale (y : A. P); r` -/
  | exhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RControl d I (A :: Γ) L .reg → RControl d I Γ L .reg
  /-- `let y = observe (y : A. P); r` -/
  | observe {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RControl d I (A :: Γ) L .reg → RControl d I Γ L .reg
  /-- `let x = new; r` -/
  | new {Γ : Ctx S} {L : S.LTy} : RControl d I (.base I.loc :: Γ) L .reg → RControl d I Γ L .reg
  /-- `let (x, y) = par (k₁. r₁) (k₂. r₂); r` (lab-assertions-par.md 1.1) -/
  | par {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      RControl d I Γ (.arr A) .reg → RControl d I Γ (.arr B) .reg →
      RControl d I (B :: A :: Γ) L .reg → RControl d I Γ L .reg

def RControl.expand {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    RControl d I Γ L P → RTm I Γ L P
  | .stoup => .stoup
  | .lam t => .lam t.expand
  | .fix t u => .fix t.expand u.expand
  | .app t v => .app t.expand v.expand
  | .let_ v t => .let_ v.expand t.expand
  | .op f v t => .op f v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand
  | .slet t u => .slet t.expand u.expand
  | .tuple _ A xs => RArity.tuple A (fun i => (xs i).expand)
  | .get _ A i t => RArity.get A i t.expand
  | .cases _ A v k => RArity.cases A v.expand (fun i => (k i).expand)
  | .inhale A P r => .inhale A P r.expand
  | .exhale A P r => .exhale A P r.expand
  | .observe A P r => .observe A P r.expand
  | .new r => .new r.expand
  | .par x y r => .par x.expand y.expand r.expand

def RControl.quote (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    RTm I Γ L P → RControl d I Γ L P
  | .stoup => .stoup
  | .fst t => .get d.pair (two _ _) 0 (RControl.quote d t)
  | .snd t => .get d.pair (two _ _) 1 (RControl.quote d t)
  | .pair t u => .tuple d.pair (two _ _) (Fin.cases (RControl.quote d t) (fun _ => RControl.quote d u))
  | .top => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .lam t => .lam (RControl.quote d t)
  | .fix t u => .fix (RControl.quote d t) (RControl.quote d u)
  | .app t v => .app (RControl.quote d t) (Expr.quote d v)
  | .let_ v t => .let_ (Expr.quote d v) (RControl.quote d t)
  | .op f v t => .op f (Expr.quote d v) (RControl.quote d t)
  | .letpair v t => .letpair (Expr.quote d v) (RControl.quote d t)
  | .case v t u =>
      .cases d.pair (two _ _) (Expr.quote d v) (Fin.cases (RControl.quote d t) (fun _ => RControl.quote d u))
  | .abort v => .cases d.nil Fin.elim0 (Expr.quote d v) (fun i => Fin.elim0 i)
  | .slet t u => .slet (RControl.quote d t) (RControl.quote d u)
  | .inhale A P r => .inhale A P (RControl.quote d r)
  | .exhale A P r => .exhale A P (RControl.quote d r)
  | .observe A P r => .observe A P (RControl.quote d r)
  | .new r => .new (RControl.quote d r)
  | .par x y r => .par (RControl.quote d x) (RControl.quote d y) (RControl.quote d r)

namespace CArity

variable {Γ : Ctx S} {l : S.LTy} {n : Nat}

def tuple (A : Fin n → S.LTy) (x : ∀ i, CTm T Γ l (.lab (A i))) :
    CTm T Γ l (.lab (labels.fold A)) :=
  labels.pack (P := fun a => CTm T Γ l (.lab a)) .top CTm.pair A x

def get (A : Fin n → S.LTy) (i : Fin n) (x : CTm T Γ l (.lab (labels.fold A))) :
    CTm T Γ l (.lab (A i)) :=
  labels.pick (P := fun a => CTm T Γ l (.lab a)) CTm.fst CTm.snd A i x

def arms {a b : S.Ty} (x : CTm T (a :: Γ) l .reg) (y : CTm T (b :: Γ) l .reg) :
    CTm T (.sum a b :: Γ) l .reg :=
  .case (.var .z) (x.subst Subst.wk.lift) (y.subst Subst.wk.lift)

def cases (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : ∀ i, CTm T (A i :: Γ) l .reg) : CTm T Γ l .reg :=
  sum.switch (Q := fun a => CTm T (a :: Γ) l .reg) CTm.abort CTm.let_ CTm.case
    (.abort (.var .z)) arms A v k

end CArity

inductive CControl (d : Dialect) (T : ThrModel I) : Ctx S → S.LTy → S.CTy → Type
  | stoup {Γ : Ctx S} {L : S.LTy} : CControl d T Γ L (.lab L)
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      CControl d T (A :: Γ) L .reg → CControl d T Γ L (.lab (.arr A))
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      CControl d T Γ L (.lab L') → CControl d T Γ (.prod L' M) (.lab M) → CControl d T Γ L (.lab M)
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      CControl d T Γ L (.lab (.arr A)) → Expr d S .pure Γ A → CControl d T Γ L .reg
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Expr d S .pure Γ A → CControl d T (A :: Γ) L .reg → CControl d T Γ L .reg
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Expr d S .pure Γ (S.esrc f) → CControl d T (S.etrg f :: Γ) L .reg → CControl d T Γ L .reg
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Expr d S .pure Γ (.prod A B) → CControl d T (B :: A :: Γ) L .reg → CControl d T Γ L .reg
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      CControl d T Γ L (.lab M) → CControl d T Γ M P → CControl d T Γ L P
  | tuple {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) :
      (∀ i, CControl d T Γ L (.lab (A i))) → CControl d T Γ L (.lab (labels.fold A))
  | get {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n) (A : Fin n → S.LTy) (i : Fin n) :
      CControl d T Γ L (.lab (labels.fold A)) → CControl d T Γ L (.lab (A i))
  | cases {Γ : Ctx S} {L : S.LTy} {n : Nat} (f : Form d n)
      (X : Fin n → S.Ty) : Expr d S .pure Γ (sum.fold X) →
      (∀ i, CControl d T (X i :: Γ) L .reg) → CControl d T Γ L .reg
  /-- `let y = inhale (y : A. P); r` -/
  | inhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CControl d T (A :: Γ) L .reg → CControl d T Γ L .reg
  /-- `let y = exhale (y : A. P); r` -/
  | exhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CControl d T (A :: Γ) L .reg → CControl d T Γ L .reg
  /-- `let y = observe (y : A. P); r` -/
  | observe {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CControl d T (A :: Γ) L .reg → CControl d T Γ L .reg
  /-- `let x = new; r` -/
  | new {Γ : Ctx S} {L : S.LTy} : CControl d T (.base I.loc :: Γ) L .reg → CControl d T Γ L .reg
  /-- `let a = fork[P, Q] (k'. r_c); r` -/
  | fork {Γ : Ctx S} {L : S.LTy} (P Q : FmlIn T Γ) :
      CControl d T Γ (.arr .unit) .reg → CControl d T (.base T.tid :: Γ) L .reg → CControl d T Γ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {L : S.LTy} :
      Expr d S .pure Γ (.base T.tid) → CControl d T Γ L .reg → CControl d T Γ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {L : S.LTy} :
      Expr d S .pure Γ (.base T.tid) → CControl d T Γ L .reg → CControl d T Γ L .reg
  /-- `let ℓ = newlock[R]; r` -/
  | newlock {Γ : Ctx S} {L : S.LTy} (R : FmlIn T Γ) :
      CControl d T (.base T.lck :: Γ) L .reg → CControl d T Γ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {L : S.LTy} :
      Expr d S .pure Γ (.base T.lck) → CControl d T Γ L .reg → CControl d T Γ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {L : S.LTy} :
      Expr d S .pure Γ (.base T.lck) → CControl d T Γ L .reg → CControl d T Γ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {L : S.LTy} :
      Expr d S .pure Γ (.base T.lck) → CControl d T Γ L .reg → CControl d T Γ L .reg

def CControl.expand {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    CControl d T Γ L P → CTm T Γ L P
  | .stoup => .stoup
  | .lam t => .lam t.expand
  | .fix t u => .fix t.expand u.expand
  | .app t v => .app t.expand v.expand
  | .let_ v t => .let_ v.expand t.expand
  | .op f v t => .op f v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand
  | .slet t u => .slet t.expand u.expand
  | .tuple _ A xs => CArity.tuple A (fun i => (xs i).expand)
  | .get _ A i t => CArity.get A i t.expand
  | .cases _ A v k => CArity.cases A v.expand (fun i => (k i).expand)
  | .inhale A P r => .inhale A P r.expand
  | .exhale A P r => .exhale A P r.expand
  | .observe A P r => .observe A P r.expand
  | .new r => .new r.expand
  | .fork P Q c r => .fork P Q c.expand r.expand
  | .join v r => .join v.expand r.expand
  | .detach v r => .detach v.expand r.expand
  | .newlock R r => .newlock R r.expand
  | .acquire v r => .acquire v.expand r.expand
  | .release v r => .release v.expand r.expand
  | .destroy v r => .destroy v.expand r.expand

def CControl.quote (d : Dialect) {Γ : Ctx S} {L : S.LTy} {P : S.CTy} :
    CTm T Γ L P → CControl d T Γ L P
  | .stoup => .stoup
  | .fst t => .get d.pair (two _ _) 0 (CControl.quote d t)
  | .snd t => .get d.pair (two _ _) 1 (CControl.quote d t)
  | .pair t u => .tuple d.pair (two _ _) (Fin.cases (CControl.quote d t) (fun _ => CControl.quote d u))
  | .top => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .lam t => .lam (CControl.quote d t)
  | .fix t u => .fix (CControl.quote d t) (CControl.quote d u)
  | .app t v => .app (CControl.quote d t) (Expr.quote d v)
  | .let_ v t => .let_ (Expr.quote d v) (CControl.quote d t)
  | .op f v t => .op f (Expr.quote d v) (CControl.quote d t)
  | .letpair v t => .letpair (Expr.quote d v) (CControl.quote d t)
  | .case v t u =>
      .cases d.pair (two _ _) (Expr.quote d v) (Fin.cases (CControl.quote d t) (fun _ => CControl.quote d u))
  | .abort v => .cases d.nil Fin.elim0 (Expr.quote d v) (fun i => Fin.elim0 i)
  | .slet t u => .slet (CControl.quote d t) (CControl.quote d u)
  | .inhale A P r => .inhale A P (CControl.quote d r)
  | .exhale A P r => .exhale A P (CControl.quote d r)
  | .observe A P r => .observe A P (CControl.quote d r)
  | .new r => .new (CControl.quote d r)
  | .fork P Q c r => .fork P Q (CControl.quote d c) (CControl.quote d r)
  | .join v r => .join (Expr.quote d v) (CControl.quote d r)
  | .detach v r => .detach (Expr.quote d v) (CControl.quote d r)
  | .newlock R r => .newlock R (CControl.quote d r)
  | .acquire v r => .acquire (Expr.quote d v) (CControl.quote d r)
  | .release v r => .release (Expr.quote d v) (CControl.quote d r)
  | .destroy v r => .destroy (Expr.quote d v) (CControl.quote d r)

end SSA.Indexed
