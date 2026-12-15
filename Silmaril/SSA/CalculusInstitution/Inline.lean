module

public import Silmaril.SSA.CalculusInstitution.Syntax

/-! # Substitute a signature map through Krishnaswami's λ_iter syntax -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.SigMap

open _root_.SSA

variable {S T : Sig} (f : SigMap S T)

abbrev ty : S.Ty → T.Ty := substTy f.base

abbrev ctx (Γ : Ctx S) : Ctx T := Γ.map f.ty

def var : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → Var (f.ctx Γ) (f.ty A)
  | _, _, .z => .z
  | _, _, .s x => .s (var x)

def popAt {Γ : Ctx T} {A B : T.Ty} {ε : Eff} (p : T.POp) (s : A = T.psrc p) (t : B = T.ptrg p)
    (a : Tm T ε Γ A) : Tm T ε Γ B :=
  t.symm ▸ Tm.pop p (s ▸ a)

def eopAt {Γ : Ctx T} {A B : T.Ty} (e : T.EOp) (s : A = T.esrc e) (t : B = T.etrg e)
    (a : Tm T .imp Γ A) : Tm T .imp Γ B :=
  t.symm ▸ Tm.eop e (s ▸ a)

/-- Substitute data types and instructions. De Bruijn positions and the effect
index are unchanged even when the map identifies sorts. -/
def tm : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Tm T ε (f.ctx Γ) (f.ty A)
  | _, _, _, .var x => .var (f.var x)
  | _, _, _, .pop p a => popAt (f.pop p) (f.psrc p) (f.ptrg p) (tm a)
  | _, _, _, .eop e a => eopAt (f.eop e) (f.esrc e) (f.etrg e) (tm a)
  | _, _, _, .let_ a b => .let_ (tm a) (tm b)
  | _, _, _, .unit => .unit
  | _, _, _, .pair a b => .pair (tm a) (tm b)
  | _, _, _, .letpair a b => .letpair (tm a) (tm b)
  | _, _, _, .inl a => .inl (tm a)
  | _, _, _, .inr a => .inr (tm a)
  | _, _, _, .case a b c => .case (tm a) (tm b) (tm c)
  | _, _, _, .abort a => .abort (tm a)
  | _, _, _, .iter a b => .iter (tm a) (tm b)

def equation {ε : Eff} (e : Equation (direct ε) S) : Equation (direct ε) T :=
  ⟨(f.ctx e.judgment.1, f.ty e.judgment.2), f.tm e.lhs, f.tm e.rhs⟩

/-- Lift a data-type substitution to label arguments and records. -/
@[reducible]
def lty : S.LTy → T.LTy
  | .arr a => .arr (f.ty a)
  | .prod l m => .prod (lty l) (lty m)
  | .top => .top

@[reducible]
def cty : S.CTy → T.CTy
  | .lab l => .lab (f.lty l)
  | .reg => .reg

theorem erase (l : S.LTy) : (f.lty l).erase = f.ty l.erase := by
  induction l <;> simp [LTy.erase, ty, substTy, *]

def opAt {Γ : Ctx T} {L : T.LTy} {A B : T.Ty} (e : T.EOp) (s : A = T.esrc e)
    (t : B = T.etrg e) (a : Tm T .pure Γ A) (b : Reg T (B :: Γ) L) : Reg T Γ L :=
  LTm.op e (s ▸ a) (t ▸ b)

/-- Change the vocabulary in labels and regions, including stoup lets and fix. -/
def ltm : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    LTm T (f.ctx Γ) (f.lty L) (f.cty P)
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (ltm t)
  | _, _, _, .snd t => .snd (ltm t)
  | _, _, _, .pair t u => .pair (ltm t) (ltm u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (ltm r)
  | _, _, _, .fix t u => .fix (ltm t) (ltm u)
  | _, _, _, .app t a => .app (ltm t) (f.tm a)
  | _, _, _, .let_ a r => .let_ (f.tm a) (ltm r)
  | _, _, _, .op e a r => opAt (f.eop e) (f.esrc e) (f.etrg e) (f.tm a) (ltm r)
  | _, _, _, .letpair a r => .letpair (f.tm a) (ltm r)
  | _, _, _, .case a r s => .case (f.tm a) (ltm r) (ltm s)
  | _, _, _, .abort a => .abort (f.tm a)
  | _, _, _, .slet t u => .slet (ltm t) (ltm u)

def labelEquation (e : Equation labels S) : Equation labels T :=
  ⟨(f.ctx e.judgment.1, f.lty e.judgment.2.1, f.cty e.judgment.2.2),
    f.ltm e.lhs, f.ltm e.rhs⟩

end Silmaril.SSA.CalculusInstitution.SigMap
