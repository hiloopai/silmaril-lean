module

public import Silmaril.Logic.Lem.Recursion.NatMatch.Defs
public import Silmaril.Logic.Lem.Recursion.Ranked.Check

/-! # Typed arm templates and the ranked subterm of a power call -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core Indreln.Binders Directives

variable {F : Fragment}

abbrev Base (F : Fragment) (k : Kind) := Term F (one k.type) k.type
abbrev StepTerm (F : Fragment) (k : Kind) := Term F ((one .nat).push k.type) k.type
abbrev Input (F : Fragment) (t : Ty 1) := Term F (one .nat) t

def empty (l : Hom Lists.fragment F) : Base F .repeat :=
  .lam (.lam ((Lists.nil elt).map l))

def extend (l : Hom Lists.fragment F) : StepTerm F .repeat :=
  .lam (.lam (.app (.app ((Lists.cons elt).map l) (.var 0)) (.app (.app (.var 2) (.var 3)) (.var 0))))

def zeroList (l : Hom Lists.fragment F) : Base F .generate :=
  .lam (.lam ((Lists.nil elt).map l))

abbrev genCtx := (((one .nat).push Kind.generate.type).push builder).push .nat

/-- No recursive oracle, argument or pattern binder may occur in put. -/
def closedPut : Ren Fin.elim0 genCtx := fun i => i.elim0

def nextList (put : Term F Fin.elim0 combine) : StepTerm F .generate :=
  .lam (.lam (.app (.app (rename closedPut put) (.app (.var 1) (.var 3)))
    (.app (.app (.var 2) (.var 1)) (.var 3))))

def initial : Base F .square := .lam (.lam (.lam (.lam (.var 2))))

def last : Base F .square := .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 2)) (.var 1)))))

abbrev inputs := (((((one .nat).push Kind.square.type).push op).push elt).push elt).push .nat

/-- Keep only the exponent, dropping even the offset binder and recursive name. -/
def exponent : Ren (one .nat) inputs := Fin.cases ⟨0, rfl⟩ fun i => i.elim0

def advance (d : Hom Data.fragment F) (test : Input F .bool) (key : Input F .nat) : StepTerm F .square :=
  let update : Term F inputs elt := .app (.app (.app ((Data.cond elt).map d)
    (rename exponent test)) (.var 2)) (.app (.app (.var 3) (.var 2)) (.var 1))
  let next : Term F inputs elt := .app (.app (.var 3) (.var 1)) (.var 1)
  .lam (.lam (.lam (.lam (.app (.app (.app (.app (.var 4) (.var 3)) update) next) (rename exponent key)))))

/-- Specialization proposes a ground term. The checker must verify
the reverse instantiation before using a monomorphic observation. -/
def rigidType (t : Ty 1) := (t.subst (fun _ => (.nat : Ty 0))).subst Fin.elim0 = t

instance (t : Ty 1) : Decidable (rigidType t) := inferInstanceAs (Decidable (_ = t))

def rigid {d : Nat} : Linked F 1 d → Bool
  | .var _ | .bool _ => true
  | .global r => decide (∀ i, rigidType (r.args i))
  | .lam a u => decide (rigidType a) && rigid u
  | .app f u => rigid f && rigid u

def ground (t : Input F .nat) : Term F (one (.nat : Ty 0)) .nat :=
  Inline.instantiate (fun _ => .nat) (Fin.cases rfl fun i => i.elim0) t

def liftKey (t : Term F (one (.nat : Ty 0)) .nat) : Input F .nat :=
  Inline.instantiate Fin.elim0 (Fin.cases rfl fun i => i.elim0) t

def Halves {I : TypeModel} (M : Model F) (t : Input F .nat) : Prop :=
  ∀ δ (j : Nat), t.eval M δ ((emptyEnv δ).push (a := .nat) j) = j / 2

end Silmaril.Logic.Lem.Recursion.NatMatch
