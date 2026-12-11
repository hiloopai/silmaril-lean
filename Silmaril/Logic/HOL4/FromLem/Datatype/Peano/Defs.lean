module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Thms
public import Silmaril.Logic.HOL4.FromLem.Names.Pin
public import Silmaril.Logic.HOL4.Notation
public import Silmaril.Logic.Lem.Datatype.Simple.Thms
public import Silmaril.Logic.Lem.Indreln.Examples.Defs

@[expose] public section

/-! # The native datatype generated for Lem's indreln2 example -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Peano

open Lem

abbrev decl : Core.Datatype.Decl := ⟨["Indreln2"], "nat", 0, [⟨"Z", [], 0⟩, ⟨"S", [], 1⟩]⟩
abbrev group := Lem.Datatype.Simple.group decl
abbrev root := Lem.Datatype.Simple.root decl
abbrev base := Lem.Datatype.Simple.tag decl 0
abbrev step := Lem.Datatype.Simple.tag decl 1

def head : QName := ⟨"indreln2", "nat"⟩
def z : Mapping.Route := ⟨["Indreln2", "Z"], ⟨"indreln2", "Z"⟩, .generated⟩
def s : Mapping.Route := ⟨["Indreln2", "S"], ⟨"indreln2", "S0"⟩, .generated⟩
def plan : Mapping.Plan := ⟨[z, s], by decide⟩

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

def pin : B.Pin :=
  ⟨⟨decl.head, Fin.elim0⟩, head, by decide, by decide, by decide, by decide, fresh⟩

def natTy : Ty (pin B fresh).ops 0 := .op head 0 rfl (by decide)

def zName : FreshName (Signature.empty (pin B fresh).ops) := ⟨z.target, by decide, rfl⟩
def sName : FreshName ((zName B fresh).declare (.ground (natTy B fresh))) := ⟨s.target, by decide, rfl⟩
def sig := (sName B fresh).declare (.ground (.arr (natTy B fresh) (natTy B fresh)))

def zero {Γ} : Term (sig B fresh) Γ (natTy B fresh) :=
  .const ⟨z.target, .ground (natTy B fresh), Fin.elim0⟩ rfl

def succ {Γ} : Term (sig B fresh) Γ (.arr (natTy B fresh) (natTy B fresh)) :=
  .const ⟨s.target, .ground (.arr (natTy B fresh) (natTy B fresh)), Fin.elim0⟩ rfl

/-- Use the original nominal Peano declarations from the linked relation blocks. -/
def link : Link (pin B fresh).library Lem.Indreln.Examples.Peano.fragment (sig B fresh) where
  key | _, .z => z.target | _, .s => s.target
  covers | _, .z, i => i.elim0 | _, .s, i => i.elim0
  declared | _, .z => rfl | _, .s => rfl

def injectivity : Sentence (sig B fresh) :=
  hol4%[∀ x y, ([succ B fresh] x = [succ B fresh] y) = (x = y)]

def distinct : Sentence (sig B fresh) :=
  hol4%[∀ x, ([succ B fresh] x = [zero B fresh]) = [.bool false]]

def inductionLaw : Sentence (sig B fresh) :=
  hol4%[∀ p, p [zero B fresh] ∧ (∀ n, p n → p ([succ B fresh] n)) → (∀ n, p n)]

variable (R : Ty (pin B fresh).ops 0)

def stepTy := Fam.arr (natTy B fresh) (.arr R R)

def body {Γ} : Term (sig B fresh) (.arr (natTy B fresh) R :: stepTy B fresh R :: R :: Γ) .bool :=
  hol4%[a f h ⊢ h [zero B fresh] = a ∧ (∀ n, h ([succ B fresh] n) = f n (h n))]

def clauses : Term (sig B fresh) []
    (.arr R (.arr (stepTy B fresh R) (.arr (.arr (natTy B fresh) R) .bool))) :=
  .lam R (.lam _ (.lam _ (body B fresh R)))

/-- HOL4's nat_Axiom is a theorem of existence, with the predecessor
available to the step function. -/
def recursion : Sentence (sig B fresh) :=
  hol4%[∀ a f, ∃ h, [body B fresh R]]

/-- Construct a recursion term by selection. No additional name is declared. -/
def recursor {Γ} : Term (sig B fresh) Γ
    (.arr R (.arr (stepTy B fresh R) (.arr (natTy B fresh) R))) :=
  .lam R (.lam _ (.choice (.lam _ (body B fresh R))))

/-- Keep exactly the two no-confusion clauses and induction. -/
def laws : Set (Sentence (sig B fresh)) :=
  {injectivity B fresh, distinct B fresh, inductionLaw B fresh}

variable {B fresh} (X : Model (sig B fresh))

abbrev Carrier := Value X.families (natTy B fresh)
noncomputable def start : Carrier X := (zero B fresh).closed X
noncomputable def next : Carrier X → Carrier X := (succ B fresh).closed X

def Equations {Y : Type} (a : Y) (f : Carrier X → Y → Y) (h : Carrier X → Y) : Prop :=
  h (start X) = a ∧ ∀ n, h (next X n) = f n (h n)

def Holds : Prop := ∀ p ∈ laws B fresh, p.closed X = true

end Silmaril.Logic.HOL4.FromLem.Datatype.Peano
