module

public import Silmaril.Logic.Hoare.Fragment.Rules
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra CategoryTheory
universe u v w

/-- A wrapper keeps this category local to a fragment presentation.
The raw input type can simultaneously carry other category structures. -/
structure Boundary (P : Program.{u, v, w}) where
  entry : P.Input

variable {P : Program.{u, v, w}} [Algebra P] [Lawful P]

/-- Keep arbitrary final output indices, including ones outside the image of `out`. -/
abbrev Hom (i : P.Input) (o : P.Output) : Type w :=
  Quotient (Lawful.equiv (P := P) (i := i) (o := o))

def ofCode {i o} (a : P.Code i o) : Hom i o := Quotient.mk _ a

def comp {i j : P.Input} {o : P.Output} : Hom i (out j) → Hom j o → Hom i o :=
  Quotient.map₂ seq fun _ _ e _ _ f => Lawful.seq_congr e f

@[simp] theorem ofCode_eq {i o} {a b : P.Code i o} :
    ofCode a = ofCode b ↔ Lawful.equiv.r a b :=
  ⟨Quotient.exact, Quotient.sound⟩

@[simp] theorem comp_ofCode {i j o} (a : P.Code i (out j)) (b : P.Code j o) :
    comp (ofCode a) (ofCode b) = ofCode (seq a b) := rfl

/-- The homs between entries are equivalence classes of open fragments. -/
instance : Category.{w} (Boundary P) where
  Hom i j := Hom i.entry (out j.entry)
  id i := ofCode (skip i.entry)
  comp := comp
  id_comp a := Quotient.inductionOn a fun a => Quotient.sound (Lawful.skip_seq a)
  comp_id a := Quotient.inductionOn a fun a => Quotient.sound (Lawful.seq_skip a)
  assoc a b c := Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (Lawful.assoc a b c)

/-- A semantic logic descends to the quotient precisely via invariance
of both judgments. Raw syntax is still available via `ofCode`. -/
abbrev quotientProgram (P : Program) [Algebra P] [Lawful P] := Program.of (Hom (P := P))

def quotientLogic (L : HoareLogic P) [Respects L] : HoareLogic (quotientProgram P) where
  Pre := L.Pre
  Post := L.Post
  partialValid p a q := Quotient.liftOn a (fun c => PartialCorrectness L p c q)
    (fun _ _ h => propext (Respects.partial_iff h))
  must p a := Quotient.liftOn a (fun c => L.must p c)
    (fun _ _ h => propext (Respects.must_iff h))

variable (L : HoareLogic P) [Respects L] {i o} (p : L.Pre i) (a : P.Code i o) (q : L.Post i o)

@[simp] theorem partial_ofCode :
    PartialCorrectness (quotientLogic L) p (ofCode a) q ↔ PartialCorrectness L p a q := Iff.rfl

@[simp] theorem total_ofCode :
    TotalCorrectness (quotientLogic L) p (ofCode a) q ↔ TotalCorrectness L p a q := Iff.rfl

end Silmaril.Logic.Hoare.Fragment
