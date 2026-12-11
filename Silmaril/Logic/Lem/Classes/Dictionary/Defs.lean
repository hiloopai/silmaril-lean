module

public import Silmaril.Logic.Lem.Core.Library.Defs
public import Silmaril.Logic.Lem.Core.Thms
public import Silmaril.Logic.Lem.Core.Curried.Thms

/-! # Class dictionaries and qualified Core schemes -/

@[expose] public section

namespace Silmaril.Logic.Lem.Classes
open Core

variable {F G : Fragment} {m n d k : Nat} {Γ : Ctx n d}

namespace Dictionary

/-- Right-associated products in method declaration order. The empty tail
is represented by a Boolean. No method projects the tail. -/
def type : {k : Nat} → (Fin k → Ty n) → Ty n
  | 0, _ => .bool
  | _ + 1, ts => .prod (ts 0) (type (fun i => ts i.succ))

theorem subst_type (ts : Fin k → Ty m) (σ : Fin m → Ty n) :
    (type ts).subst σ = type (fun i => (ts i).subst σ) := by
  induction k <;> simp only [type, Ty.subst, *]

def pack (ops : Hom Data.fragment F) : {k : Nat} → {ts : Fin k → Ty n} →
    ((i : Fin k) → Term F Γ (ts i)) → Term F Γ (type ts)
  | 0, _, _ => .bool true
  | _ + 1, ts, xs =>
    .app (.app ((Data.pair (ts 0) (type (fun i => ts i.succ))).map ops) (xs 0))
      (pack ops (fun i => xs i.succ))

def project (ops : Hom Data.fragment F) : {k : Nat} → {ts : Fin k → Ty n} →
    Term F Γ (type ts) → (i : Fin k) → Term F Γ (ts i)
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, ts, t, i =>
    let tail := type (fun j => ts j.succ)
    Fin.cases (.app ((Data.fst (ts 0) tail).map ops) t)
      (fun j => project ops (.app ((Data.snd (ts 0) tail).map ops) t) j) i

/-- Read one component of a semantic dictionary. -/
def get [TypeModel] (δ : TyEnv n) : {k : Nat} → {ts : Fin k → Ty n} →
    Val δ (type ts) → (i : Fin k) → Val δ (ts i)
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, _, x, i => Fin.cases x.1 (get δ x.2) i

end Dictionary

/-- Canonical path and ordered method signature. Type parameter zero is the carrier. -/
structure Class where
  path : List String
  methods : List (String × Ty 1)
  isInline : Bool := false
  deriving Repr

/-- Nominal arguments are functions on finite indices. Their equality
proof can use function extensionality. Construct the decision without
casting its data along that proof. -/
instance : DecidableEq Class
  | ⟨p, ms, i⟩, ⟨q, ns, j⟩ => decidable_of_iff (p = q ∧ ms = ns ∧ i = j) (by simp only [Class.mk.injEq])

abbrev Class.Field (c : Class) := Fin c.methods.length

def Class.field (c : Class) (a : Ty n) (i : c.Field) : Ty n :=
  (c.methods.get i).2.subst (fun _ => a)

def Class.dict (c : Class) (a : Ty n) : Ty n := Dictionary.type (c.field a)

theorem Class.subst_dict (c : Class) (a : Ty m) (σ : Fin m → Ty n) :
    (c.dict a).subst σ = c.dict (a.subst σ) := by
  simp only [dict, Dictionary.subst_type, field, Ty.subst_comp]
  rfl

/-- Constraints in a scheme prefix can mention only quantified parameters. -/
structure Requirement (n : Nat) where
  cls : Class
  param : Fin n
  deriving DecidableEq, Repr

structure Goal (n : Nat) where
  cls : Class
  arg : Ty n
  deriving Repr

/-- Keep the decision computational when the instance head and the
wanted type contain pointwise equal nominal argument vectors. -/
instance : DecidableEq (Goal n)
  | ⟨c, a⟩, ⟨e, b⟩ => decidable_of_iff (c = e ∧ a = b) (by simp only [Goal.mk.injEq])

def Goal.dict (g : Goal n) : Ty n := g.cls.dict g.arg

def Requirement.at (p : Requirement m) (σ : Fin m → Ty n) : Goal n := ⟨p.cls, σ p.param⟩

def Requirement.goal (p : Requirement n) : Goal n := p.at Ty.param

structure Qualified where
  plain : Core.Scheme
  needs : List (Requirement plain.arity)
  deriving DecidableEq

def Qualified.goals (s : Qualified) (σ : Fin s.plain.arity → Ty n) (i : Fin s.needs.length) :
    Goal n := (s.needs.get i).at σ

def Qualified.domains (s : Qualified) (σ : Fin s.plain.arity → Ty n) (i : Fin s.needs.length) :
    Ty n := (s.goals σ i).dict

/-- The scheme assigned to the executable global. Leading dictionary arguments
follow the source constraint order. -/
def Qualified.lower (s : Qualified) : Core.Scheme :=
  ⟨s.plain.arity, Ty.arrows (s.domains Ty.param) s.plain.body⟩

theorem Qualified.subst_lower (s : Qualified) (σ : Fin s.plain.arity → Ty n) :
    s.lower.body.subst σ = Ty.arrows (s.domains σ) (s.plain.body.subst σ) := by
  simp only [lower, Ty.subst_arrows, domains, goals, Requirement.at, Goal.dict, Class.subst_dict,
    Ty.subst]
  rfl

def Qualified.apply (s : Qualified) (sym : F.Const s.lower) (σ : Fin s.plain.arity → Ty n)
    (ds : ∀ i, Term F Γ (s.domains σ i)) : Term F Γ (s.plain.body.subst σ) :=
  Term.apps ((Ref.mk s.lower sym σ).term (s.subst_lower σ)) ds

end Silmaril.Logic.Lem.Classes
