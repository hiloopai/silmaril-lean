module

public import Silmaril.SSA.IndexedKrishnaswami.Operations

/-!
# Ordered extension of Neel Krishnaswami's `lean/SSA/EEC/Syntax.lean`

The non-indexed constructors and their binding rules are adapted from
*ssa-v2*. See `NOTICES/KrishnaswamiSSA`. Expansion and quotation are new.
-/

@[expose] public section

namespace SSA.Indexed

open SSA.EEC (VTy RTy Stoup ofTy)

variable {S : Sig} {d : Dialect}

mutual
inductive Value (d : Dialect) (S : Sig) : SSA.EEC.Ctx S → VTy S.Base → Type
  | var {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} : SSA.EEC.Var Γ A → Value d S Γ A
  | pop {Γ : SSA.EEC.Ctx S} (p : S.POp) : Value d S Γ (ofTy (S.psrc p)) → Value d S Γ (ofTy (S.ptrg p))
  | llam {Γ : SSA.EEC.Ctx S} {P Q : SSA.EEC.CTy S.Base} : Comp d S Γ (some P) Q → Value d S Γ (.lolli P Q)
  | let_ {Γ : SSA.EEC.Ctx S} {A C : VTy S.Base} : Value d S Γ A → Value d S (A :: Γ) C → Value d S Γ C
  | letpair {Γ : SSA.EEC.Ctx S} {A B C : VTy S.Base} :
      Value d S Γ (.prod A B) → Value d S (B :: A :: Γ) C → Value d S Γ C
  | tuple {Γ : SSA.EEC.Ctx S} {n : Nat} (f : Form d n) (A : Fin n → VTy S.Base) :
      (∀ i, Value d S Γ (A i)) → Value d S Γ (EEC.product.fold A)
  | get {Γ : SSA.EEC.Ctx S} {n : Nat} (f : Form d n) (A : Fin n → VTy S.Base) (i : Fin n) :
      Value d S Γ (EEC.product.fold A) → Value d S Γ (A i)
  | tag {Γ : SSA.EEC.Ctx S} {n : Nat} (f : Form d n) (A : Fin n → VTy S.Base) (i : Fin n) :
      Value d S Γ (A i) → Value d S Γ (EEC.sum.fold A)
  | cases {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} {n : Nat} (f : Form d n)
      (X : Fin n → VTy S.Base) : Value d S Γ (EEC.sum.fold X) →
      (∀ i, Value d S (X i :: Γ) A) → Value d S Γ A

inductive Comp (d : Dialect) (S : Sig) : SSA.EEC.Ctx S → Stoup S → SSA.EEC.CTy S.Base → Type
  | let_ {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : SSA.EEC.CTy S.Base} :
      Value d S Γ A → Comp d S (A :: Γ) Δ P → Comp d S Γ Δ P
  | letpair {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A B : VTy S.Base} {P : SSA.EEC.CTy S.Base} :
      Value d S Γ (.prod A B) → Comp d S (B :: A :: Γ) Δ P → Comp d S Γ Δ P
  | stoup {Γ : SSA.EEC.Ctx S} {P : SSA.EEC.CTy S.Base} : Comp d S Γ (some P) P
  | lapp {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q : SSA.EEC.CTy S.Base} :
      Value d S Γ (.lolli P Q) → Comp d S Γ Δ P → Comp d S Γ Δ Q
  | slet {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q : SSA.EEC.CTy S.Base} :
      Comp d S Γ Δ P → Comp d S Γ (some P) Q → Comp d S Γ Δ Q
  | star {Γ : SSA.EEC.Ctx S} : Comp d S Γ none .one
  | letstar {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
      Comp d S Γ Δ .one → Comp d S Γ none P → Comp d S Γ Δ P
  | tens {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : SSA.EEC.CTy S.Base} :
      Value d S Γ A → Comp d S Γ Δ P → Comp d S Γ Δ (.tensor A P)
  | lettens {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P Q : SSA.EEC.CTy S.Base} :
      Comp d S Γ Δ (.tensor A P) → Comp d S (A :: Γ) (some P) Q → Comp d S Γ Δ Q
  | lam {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : SSA.EEC.CTy S.Base} :
      Comp d S (A :: Γ) Δ P → Comp d S Γ Δ (.arr A P)
  | app {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {A : VTy S.Base} {P : SSA.EEC.CTy S.Base} :
      Comp d S Γ Δ (.arr A P) → Value d S Γ A → Comp d S Γ Δ P
  | opd {Γ : SSA.EEC.Ctx S} (f : S.EOp) : Value d S Γ (ofTy (S.esrc f)) → Comp d S Γ none (.F (ofTy (S.etrg f)))
  | opl {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} (f : S.EOp) :
      Value d S Γ (ofTy (S.esrc f)) → Comp d S Γ Δ (.arr (ofTy (S.etrg f)) .ans) → Comp d S Γ Δ .ans
  | iter {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {S₁ S₂ : RTy S.Base} :
      Comp d S Γ Δ S₁.toC → Comp d S Γ (some S₁.toC) (.oplus S₂.toC S₁.toC) → Comp d S Γ Δ S₂.toC
  | fix {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {L M : SSA.EEC.LTy S.Base} :
      Comp d S Γ Δ L.toC → Comp d S Γ (some (.with_ L.toC M.toC)) M.toC → Comp d S Γ Δ M.toC
  | tuple {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {n : Nat} (f : Form d n) (A : Fin n → SSA.EEC.CTy S.Base) :
      (∀ i, Comp d S Γ Δ (A i)) → Comp d S Γ Δ (EEC.withs.fold A)
  | get {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {n : Nat} (f : Form d n)
      (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) :
      Comp d S Γ Δ (EEC.withs.fold A) → Comp d S Γ Δ (A i)
  | tag {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {n : Nat} (f : Form d n)
      (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n) :
      Comp d S Γ Δ (A i) → Comp d S Γ Δ (EEC.oplus.fold A)
  | cases {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} {n : Nat} (f : Form d n)
      (X : Fin n → VTy S.Base) : Value d S Γ (EEC.sum.fold X) →
      (∀ i, Comp d S (X i :: Γ) Δ P) → Comp d S Γ Δ P
  | matchSum {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} {n : Nat}
      (f : Form d n) (X : Fin n → SSA.EEC.CTy S.Base) : Comp d S Γ Δ (EEC.oplus.fold X) →
      (∀ i, Comp d S Γ (some (X i)) P) → Comp d S Γ Δ P

end

mutual
def Value.expand {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} :
    Value d S Γ A → SSA.EEC.Val S Γ A
  | .var x => .var x
  | .pop p v => .pop p v.expand
  | .llam t => .llam t.expand
  | .let_ v w => .let_ v.expand w.expand
  | .letpair v w => .letpair v.expand w.expand
  | .tuple _ A xs => EEC.tuple A (fun i => (xs i).expand)
  | .get _ A i t => EEC.get A i t.expand
  | .tag _ A i t => EEC.inj A i t.expand
  | .cases _ A v k => EEC.vcases A v.expand (fun i => (k i).expand)

def Comp.expand {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
    Comp d S Γ Δ P → SSA.EEC.Cmp S Γ Δ P
  | .let_ v t => .let_ v.expand t.expand
  | .letpair v t => .letpair v.expand t.expand
  | .stoup => .stoup
  | .lapp v t => .lapp v.expand t.expand
  | .slet t u => .slet t.expand u.expand
  | .star => .star
  | .letstar t u => .letstar t.expand u.expand
  | .tens v t => .tens v.expand t.expand
  | .lettens t u => .lettens t.expand u.expand
  | .lam t => .lam t.expand
  | .app t v => .app t.expand v.expand
  | .opd f v => .opd f v.expand
  | .opl f v t => .opl f v.expand t.expand
  | .iter t u => .iter t.expand u.expand
  | .fix t u => .fix t.expand u.expand
  | .tuple _ A xs => EEC.record A (fun i => (xs i).expand)
  | .get _ A i t => EEC.proj A i t.expand
  | .tag _ A i t => EEC.inject A i t.expand
  | .cases _ A v k => EEC.ccases A v.expand (fun i => (k i).expand)
  | .matchSum _ A v k => EEC.matchSum A v.expand (fun i => (k i).expand)

end

mutual
def Value.quote (d : Dialect) {Γ : SSA.EEC.Ctx S} {A : VTy S.Base} :
    SSA.EEC.Val S Γ A → Value d S Γ A
  | .var x => .var x
  | .unit => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .pair v w => .tuple d.pair (two _ _) (both (Value.quote d v) (Value.quote d w))
  | .pop p v => .pop p (Value.quote d v)
  | .inl v => .tag d.pair (two _ _) 0 (Value.quote d v)
  | .inr v => .tag d.pair (two _ _) 1 (Value.quote d v)
  | .llam t => .llam (Comp.quote d t)
  | .let_ v w => .let_ (Value.quote d v) (Value.quote d w)
  | .letpair v w => .letpair (Value.quote d v) (Value.quote d w)
  | .case v w y =>
      .cases d.pair (two _ _) (Value.quote d v) (Fin.cases (Value.quote d w) (fun _ => Value.quote d y))
  | .abort v => .cases d.nil Fin.elim0 (Value.quote d v) (fun i => Fin.elim0 i)

def Comp.quote (d : Dialect) {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P : SSA.EEC.CTy S.Base} :
    SSA.EEC.Cmp S Γ Δ P → Comp d S Γ Δ P
  | .let_ v t => .let_ (Value.quote d v) (Comp.quote d t)
  | .letpair v t => .letpair (Value.quote d v) (Comp.quote d t)
  | .case v t u =>
      .cases d.pair (two _ _) (Value.quote d v) (Fin.cases (Comp.quote d t) (fun _ => Comp.quote d u))
  | .abort v => .cases d.nil Fin.elim0 (Value.quote d v) (fun i => Fin.elim0 i)
  | .stoup => .stoup
  | .lapp v t => .lapp (Value.quote d v) (Comp.quote d t)
  | .slet t u => .slet (Comp.quote d t) (Comp.quote d u)
  | .star => .star
  | .letstar t u => .letstar (Comp.quote d t) (Comp.quote d u)
  | .tens v t => .tens (Value.quote d v) (Comp.quote d t)
  | .lettens t u => .lettens (Comp.quote d t) (Comp.quote d u)
  | .lam t => .lam (Comp.quote d t)
  | .app t v => .app (Comp.quote d t) (Value.quote d v)
  | .pair t u => .tuple d.pair (two _ _) (both (Comp.quote d t) (Comp.quote d u))
  | .fst t => .get d.pair (two _ _) 0 (Comp.quote d t)
  | .snd t => .get d.pair (two _ _) 1 (Comp.quote d t)
  | .top => .tuple d.nil Fin.elim0 (fun i => Fin.elim0 i)
  | .inl t => .tag d.pair (two _ _) 0 (Comp.quote d t)
  | .inr t => .tag d.pair (two _ _) 1 (Comp.quote d t)
  | .match_ t u z =>
      .matchSum d.pair (two _ _) (Comp.quote d t) (Fin.cases (Comp.quote d u) (fun _ => Comp.quote d z))
  | .absurd t => .matchSum d.nil Fin.elim0 (Comp.quote d t) (fun i => Fin.elim0 i)
  | .opd f v => .opd f (Value.quote d v)
  | .opl f v t => .opl f (Value.quote d v) (Comp.quote d t)
  | .iter t u => .iter (Comp.quote d t) (Comp.quote d u)
  | .fix t u => .fix (Comp.quote d t) (Comp.quote d u)

end

end SSA.Indexed
