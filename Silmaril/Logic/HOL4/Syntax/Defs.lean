module

public import Silmaril.Logic.HOL.Intrinsic

@[expose] public section

/-! # Resolved HOL4 declarations and terms

Names are kernel pairs. Term types are saturated first-order types, with parameters
indexed locally to a scheme. See `docs/projects/logic/logic-hol4.md` for the pinned sources.
-/

namespace Silmaril.Logic.HOL4

structure QName where
  thy : String
  name : String
  deriving DecidableEq, Repr

/-- The fixed type declarations visible in a theory's ancestry. -/
abbrev TypeOps := QName → Option Nat

/-- Extension symbols cannot shadow the primitive types or the distinguished terms. -/
def QName.external (q : QName) : Prop :=
  q.thy ≠ "min" ∧ q ≠ ⟨"bool", "T"⟩ ∧ q ≠ ⟨"bool", "F"⟩ ∧ q ≠ ⟨"bool", "!"⟩

instance (q : QName) : Decidable q.external := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The last index counts arguments still required. Only saturated families
may occur under an arrow or as the argument of a type operator. -/
inductive Fam (O : TypeOps) (n : Nat) : Nat → Type where
  | var (i : Fin n) : Fam O n 0
  | bool : Fam O n 0
  | ind : Fam O n 0
  | arr (A B : Fam O n 0) : Fam O n 0
  | op (q : QName) (k : Nat) (visible : O q = some k) (ext : q.thy ≠ "min") : Fam O n k
  | arg {k : Nat} (f : Fam O n (k + 1)) (a : Fam O n 0) : Fam O n k

deriving instance DecidableEq for Fam

abbrev Ty (O : TypeOps) (n : Nat) := Fam O n 0

variable {O : TypeOps} {n m : Nat}

def Fam.vars {k : Nat} : Fam O n k → List (Fin n)
  | .var i => [i]
  | .arr A B => A.vars ++ B.vars
  | .arg f a => f.vars ++ a.vars
  | .bool | .ind | .op .. => []

def Fam.subst {k : Nat} (σ : Fin n → Ty O m) : Fam O n k → Fam O m k
  | .var i => σ i
  | .bool => .bool
  | .ind => .ind
  | .arr A B => .arr (A.subst σ) (B.subst σ)
  | .op q r h e => .op q r h e
  | .arg f a => .arg (f.subst σ) (a.subst σ)

/-- Every parameter is recoverable from the instance type. A definition
at this scheme cannot hide extra type variables in its right-hand side. -/
structure Scheme (O : TypeOps) where
  params : Nat
  type : Ty O params
  covers : ∀ i, i ∈ type.vars

deriving instance DecidableEq for Scheme

/-- One visible scheme per qualified constant. -/
structure Signature (O : TypeOps) where
  lookup : QName → Option (Scheme O)
  external : ∀ q s, lookup q = some s → q.external

def Signature.empty (O : TypeOps) : Signature O :=
  ⟨fun _ => none, fun _ _ h => nomatch h⟩

/-- A substitution witnesses the type match of `mk_thy_const`. -/
structure Instance (O : TypeOps) (n : Nat) where
  key : QName
  scheme : Scheme O
  args : Fin scheme.params → Ty O n

def Instance.type (c : Instance O n) : Ty O n := c.scheme.type.subst c.args

def Instance.visible (c : Instance O n) (S : Signature O) : Prop :=
  S.lookup c.key = some c.scheme

def Instance.subst (σ : Fin n → Ty O m) (c : Instance O n) : Instance O m :=
  ⟨c.key, c.scheme, fun i => (c.args i).subst σ⟩

/-- Index zero is the innermost binder. -/
inductive Var : List (Ty O n) → Ty O n → Type where
  | here {Γ A} : Var (A :: Γ) A
  | there {Γ A B} : Var Γ A → Var (B :: Γ) A

/-- Resolved, intrinsically typed terms. Outer variables are explicit
context entries. Equality and selection stand for saturated `min` constants. -/
inductive Term (S : Signature O) : List (Ty O n) → Ty O n → Type where
  | var {Γ A} : Var Γ A → Term S Γ A
  | const {Γ} (c : Instance O n) (declared : c.visible S) : Term S Γ c.type
  | app {Γ A B} : Term S Γ (.arr A B) → Term S Γ A → Term S Γ B
  | lam {Γ B} (A : Ty O n) : Term S (A :: Γ) B → Term S Γ (.arr A B)
  | bool {Γ} (literal : Bool) : Term S Γ .bool
  | eq {Γ A} : Term S Γ A → Term S Γ A → Term S Γ .bool
  | choice {Γ A} : Term S Γ (.arr A .bool) → Term S Γ A

/-- Lambda-bound universal quantification via `boolTheory.FORALL_DEF`. -/
def Term.all {S : Signature O} {Γ : List (Ty O n)} (A : Ty O n)
    (body : Term S (A :: Γ) .bool) : Term S Γ .bool :=
  .eq (.lam A body) (.lam A (.bool true))

abbrev Sentence (S : Signature O) := Term (n := 0) S [] .bool

/-- The ambient sorted signature is stable across constant extensions.
Only visible, matched instances may occur in a HOL4 term. -/
def kind : Nat → HOL.Kind
  | 0 => .star
  | k + 1 => .arr .star (kind k)

inductive Symbol (O : TypeOps) : HOL.HolSort → Type where
  | ind : Symbol O (.kind .star)
  | op (q : QName) (k : Nat) (visible : O q = some k) (ext : q.thy ≠ "min") :
      Symbol O (.kind (kind k))
  | const (c : Instance O 0) : Symbol O .tm

def Fam.lower {k : Nat} : Fam O 0 k → HOL.Fam (Symbol O) (kind k)
  | .var i => Fin.elim0 i
  | .bool => .boolTy
  | .ind => .primFam .ind
  | .arr A B => .arr A.lower B.lower
  | .op q r h e => .primFam (.op q r h e)
  | .arg f a => .tyApp f.lower a.lower

def Symbol.typeOf : Symbol O .tm → HOL.Ty (Symbol O)
  | .const c => c.type.lower

instance : HOL.SigTyping (Symbol O) where
  HasType s A := A = s.typeOf

instance : HOL.FunctionalSigTyping (Symbol O) where
  typeOf := Symbol.typeOf
  hasType_iff := Iff.rfl

instance : HOL.UniqueSigTyping (Symbol O) where
  unique h h' := h.trans h'.symm

def context : (Γ : List (Ty O 0)) → HOL.BoundCtx (Symbol O) Γ.length
  | [] => HOL.emptyBound
  | A :: Γ => HOL.extendBound A.lower (context Γ)

def Var.index {Γ : List (Ty O n)} {A : Ty O n} : Var Γ A → Fin Γ.length
  | .here => 0
  | .there v => v.index.succ

end Silmaril.Logic.HOL4
