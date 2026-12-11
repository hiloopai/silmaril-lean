module

public import Silmaril.Logic.HOL4.Theory.Thms

@[expose] public section

/-! # Old HOL4 terms in an ambient type signature

The arity table includes the name about to be introduced. The old
language cannot mention it, even at an instance of an old polymorphic
symbol or in an unused binder. -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O} {n k : Nat}

def Fam.avoids (q : QName) {k : Nat} : Fam O n k → Bool
  | .op r .. => q != r
  | .arr a b => a.avoids q && b.avoids q
  | .arg f a => f.avoids q && a.avoids q
  | .var _ | .bool | .ind => true

def Term.avoids (q : QName) {Γ : List (Ty O n)} {A : Ty O n} : Term S Γ A → Bool
  | .var _ => A.avoids q
  | .const c _ => c.type.avoids q
  | .app f x => f.avoids q && x.avoids q
  | .lam a t => a.avoids q && t.avoids q
  | .bool _ => true
  | .eq x y => x.avoids q && y.avoids q
  | .choice p => p.avoids q

/-- Reinterpret exactly one operator. All its other arities are
impossible by functionality of the arity table. -/
def Families.install (H : Families O) (q : QName) (visible : O q = some k)
    (X : HOL.DenoteKind (kind k)) : Families O where
  op r l h e := if eq : r = q then
    have same : k = l := Option.some.inj (visible.symm.trans (eq ▸ h))
    same ▸ X
  else H.op r l h e

def Families.AgreeOutside (q : QName) (H J : Families O) : Prop :=
  ∀ r l h e, q ≠ r → H.op r l h e = J.op r l h e

theorem Families.install_agrees (H : Families O) (q : QName) (h : O q = some k) (X) :
    H.AgreeOutside q (H.install q h X) :=
  fun _ _ _ _ ne => by simp [install, Ne.symm ne]

theorem Families.installed (H : Families O) (q : QName) (h : O q = some k) (e) (X) :
    (H.install q h X).op q k h e = X := by simp [install]

/-- Preserve every ground instance whose entire type is old. -/
def Model.AgreeOutside (q : QName) (M N : Model S) : Prop :=
  M.families.AgreeOutside q N.families ∧ ∀ (c : Instance O 0) h, c.type.avoids q →
    HEq (M.value c.key c.scheme h c.args) (N.value c.key c.scheme h c.args)

/-- Fresh operator slots may include several mutually recursive types. -/
def Families.AgreeOff (U : Set QName) (H J : Families O) : Prop :=
  ∀ r l h e, r ∉ U → H.op r l h e = J.op r l h e

/-- Retain the values of all ground instances outside these slots. -/
def Model.AgreeOff (U : Set QName) (M N : Model S) : Prop :=
  M.families.AgreeOff U N.families ∧ ∀ (c : Instance O 0) h, (∀ q ∈ U, c.type.avoids q) →
    HEq (M.value c.key c.scheme h c.args) (N.value c.key c.scheme h c.args)

theorem Families.agreeOff_singleton {q : QName} {H J : Families O} :
    H.AgreeOff {q} J ↔ H.AgreeOutside q J := by
  simp only [AgreeOff, AgreeOutside, Set.mem_singleton_iff, ne_eq, eq_comm (a := q)]

theorem Model.agreeOff_singleton {q : QName} {M N : Model S} :
    M.AgreeOff {q} N ↔ M.AgreeOutside q N := by
  simp only [AgreeOff, AgreeOutside, Families.agreeOff_singleton, Set.mem_singleton_iff, forall_eq]

end Silmaril.Logic.HOL4
