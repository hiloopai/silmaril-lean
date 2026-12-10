module

public import Silmaril.Logic.HOL4.Theory.Thms

@[expose] public section

/-! # Adding a visible constant

A declaration records a type and no equations. The caller supplies the
value when extending an interpretation. -/

namespace Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O}

abbrev Scheme.ground (a : Ty O 0) : Scheme O := ⟨0, a, fun i => i.elim0⟩

structure FreshName (S : Signature O) where
  key : QName
  external : key.external
  fresh : S.lookup key = none

namespace FreshName

def check (S : Signature O) (q : QName) : Option (FreshName S) :=
  if h : q.external ∧ S.lookup q = none then some ⟨q, h.1, h.2⟩ else none

variable (f : FreshName S) (s : Scheme O)

def declare : Signature O where
  lookup q := if q = f.key then some s else S.lookup q
  external q t h := by
    by_cases eq : q = f.key
    · exact eq.symm ▸ f.external
    · exact S.external q t (by simpa [eq] using h)

theorem declared : (f.declare s).lookup f.key = some s := by simp [declare]

theorem inclusion : S ≤ f.declare s := by
  intro q t h
  have ne : q ≠ f.key := by rintro rfl; simp [f.fresh] at h
  simpa [declare, ne] using h

def assign (M : Model S) (v : s.Meaning M.families) : Model (f.declare s) where
  families := M.families
  value q t h :=
    if eq : q = f.key then
      have same : s = t := Option.some.inj ((f.declared s).symm.trans (eq ▸ h))
      same ▸ v
    else M.value q t (by simpa [declare, eq] using h)

variable (a : Ty O 0)

def ref : Term (f.declare (.ground a)) [] a :=
  let c : Term (f.declare (.ground a)) [] (a.subst Fin.elim0) :=
    .const ⟨f.key, .ground a, Fin.elim0⟩ (f.declared _)
  cast (congrArg (Term (f.declare (.ground a)) []) (Fam.subst_ground a Fin.elim0)) c

def give (M : Model S) (x : Value M.families a) : Model (f.declare (.ground a)) :=
  f.assign (.ground a) M fun τ => (Fam.subst_ground a τ).symm ▸ x

end FreshName
end Silmaril.Logic.HOL4
