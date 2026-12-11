module

public import Silmaril.Logic.Isabelle.Logics.LCF.Domains.Thms
public import Mathlib.Tactic.DeriveCountable

/-! # Intrinsically sorted LCF terms, predicates and their domain interpretation -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open OmegaCompletePartialOrder Silmaril.Semantics.Domain

/-- Every parameter ranges over the source class `cpo`. -/
inductive Ty where
  | tr | void
  | param (n : ℕ)
  | arr (a b : Ty) | prod (a b : Ty) | sum (a b : Ty)
  deriving DecidableEq, Repr, Countable

/-- The input is an environment. A binder extends it by a product on the right. -/
inductive Tm : Ty → Ty → Type where
  | input {g} : Tm g g
  | par {g a} (n : ℕ) : Tm g a
  | uu {g a} : Tm g a
  | bit {g} (b : Bool) : Tm g .tr
  | void {g} : Tm g .void
  | lam {g a b} : Tm (.prod g a) b → Tm g (.arr a b)
  | app {g a b} : Tm g (.arr a b) → Tm g a → Tm g b
  | fix {g a} : Tm g (.arr a a) → Tm g a
  | cond {g a} : Tm g .tr → Tm g a → Tm g a → Tm g a
  | pair {g a b} : Tm g a → Tm g b → Tm g (.prod a b)
  | fst {g a b} : Tm g (.prod a b) → Tm g a
  | snd {g a b} : Tm g (.prod a b) → Tm g b
  | inl {g a b} : Tm g a → Tm g (.sum a b)
  | inr {g a b} : Tm g b → Tm g (.sum a b)
  | when {g a b c} : Tm g (.arr a c) → Tm g (.arr b c) → Tm g (.sum a b) → Tm g c
  | sub {g a b} : Tm a b → Tm g a → Tm g b
  deriving Repr, Countable

section
variable {g a b : Ty}

abbrev Tm.arg : Tm (.prod g a) a := .snd .input
abbrev Tm.up (t : Tm g a) : Tm (.prod g b) a := t.sub (.fst .input)

end

/-- `adm` binds one variable, just as a quantifier does. -/
inductive Form : Ty → Type where
  | pred {g} (n : ℕ) : Form g
  | bot {g} : Form g
  | eq {g a} : Tm g a → Tm g a → Form g
  | less {g a} : Tm g a → Tm g a → Form g
  | conj {g} : Form g → Form g → Form g
  | disj {g} : Form g → Form g → Form g
  | imp {g} : Form g → Form g → Form g
  | all {g a} : Form (.prod g a) → Form g
  | ex {g a} : Form (.prod g a) → Form g
  | adm {g a} : Form (.prod g a) → Form g
  | sub {g a} : Form a → Tm g a → Form g
  deriving Repr, Countable

variable {g a b : Ty}

abbrev Form.neg (p : Form g) := p.imp .bot
abbrev Form.iff (p q : Form g) := (p.imp q).conj (q.imp p)
abbrev Form.inst (p : Form (.prod g a)) (x : Tm g a) := p.sub (.pair .input x)
abbrev Form.pull (p : Form (.prod g a)) (t : Tm (.prod g b) a) :=
  p.sub (.pair (.fst .input) t)
abbrev Form.swap (p : Form (.prod (.prod g a) b)) : Form (.prod (.prod g b) a) :=
  p.sub (.pair (.pair (.fst (.fst .input)) .arg) (.snd (.fst .input)))

noncomputable section

def domain (D : ℕ → DomainCat.{0}) : Ty → DomainCat.{0}
  | .tr => .of (Part Bool)
  | .void => .of (Part Empty)
  | .param n => D n
  | .arr a b => .of (domain D a →𝒄 domain D b)
  | .prod a b => .of (domain D a × domain D b)
  | .sum a b => .of (StrictSum (domain D a) (domain D b))

structure Model where
  types : ℕ → DomainCat.{0}
  par : ∀ a, ℕ → domain types a
  pred : ∀ a, ℕ → domain types a → Prop

abbrev Model.D (M : Model) := domain M.types

/-- Terms denote continuous maps even when their result is a function. -/
def denote (M : Model) : {g a : Ty} → Tm g a → M.D g →𝒄 M.D a
  | _, _, .input => ContinuousHom.id
  | _, a, .par n => ContinuousHom.const (M.par a n)
  | _, _, .uu => ContinuousHom.const ⊥
  | _, _, .bit b => ContinuousHom.const (Part.some b)
  | _, _, .void => ContinuousHom.const ⊥
  | _, _, .lam t => curry (denote M t)
  | _, _, .app f t => evalHom'.comp (pairHom (denote M f) (denote M t))
  | _, _, .fix f => fixHom.comp (denote M f)
  | _, _, .cond p t u => cond.comp (pairHom (denote M p) (pairHom (denote M t) (denote M u)))
  | _, _, .pair t u => pairHom (denote M t) (denote M u)
  | _, _, .fst t => fstHom.comp (denote M t)
  | _, _, .snd t => sndHom.comp (denote M t)
  | _, _, .inl t => (ContinuousHom.ofFun inl inl_continuous).comp (denote M t)
  | _, _, .inr t => (ContinuousHom.ofFun inr inr_continuous).comp (denote M t)
  | _, _, .when f h t => (ContinuousHom.ofFun whenFun when_continuous).comp
      (pairHom (denote M f) (pairHom (denote M h) (denote M t)))
  | _, _, .sub t u => (denote M t).comp (denote M u)

/-- Source `adm` is chain closure. The bottom case of induction is a separate premise. -/
def holds (M : Model) : {g : Ty} → Form g → M.D g → Prop
  | g, .pred n, x => M.pred g n x
  | _, .bot, _ => False
  | _, .eq t u, x => denote M t x = denote M u x
  | _, .less t u, x => denote M t x ≤ denote M u x
  | _, .conj p q, x => holds M p x ∧ holds M q x
  | _, .disj p q, x => holds M p x ∨ holds M q x
  | _, .imp p q, x => holds M p x → holds M q x
  | _, .all p, x => ∀ y, holds M p (x, y)
  | _, .ex p, x => ∃ y, holds M p (x, y)
  | _, .adm p, x => ChainClosed {y | holds M p (x, y)}
  | _, .sub p t, x => holds M p (denote M t x)

end
end Silmaril.Logic.Isabelle.Logics.LCF
