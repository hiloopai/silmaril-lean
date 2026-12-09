module

public import Silmaril.Automata.Institution.Thms
public import Silmaril.Logic.Institution.Morphism
public import Silmaril.Semantics.MaurerWP.Thms

/-! Strict finite-word specifications with named state predicates and observable
replies. The underlying signature of names and labels belongs to the machine
institution. See [the guide](../../../docs/maurer-inst.md). -/

@[expose] public section

namespace Silmaril.Automata.MaurerInstitution

open CategoryTheory Silmaril.Semantics

/-- A name and label signature extended by names for unary state predicates. -/
structure Sig where
  base : Inst.Sig
  Pred : Type

structure Sig.Hom (A B : Sig) where
  base : A.base ⟶ B.base
  pred : A.Pred → B.Pred

instance : Category Sig where
  Hom := Sig.Hom
  id A := ⟨𝟙 A.base, id⟩
  comp f g := ⟨f.base ≫ g.base, g.pred ∘ f.pred⟩

/-- Forget predicate symbols. This is the signature part of the LTS morphism. -/
def Sig.forget : Sig ⥤ Inst.Sig where
  obj := Sig.base
  map f := f.base

variable {A B : Sig} {R T : Type}

/-- A strict triple can constrain the entire ordered list of replies.
The other constructor imports the machine institution's language unchanged. -/
inductive Sen (R : Type) (A : Sig) where
  | check (pre : A.Pred) (word : List A.base.Lb) (accept : List R → Prop) (post : A.Pred)
  | lts (φ : Inst.Sen A.base)

def Sen.triple (p : A.Pred) (w : List A.base.Lb) (q : A.Pred) : Sen R A :=
  .check p w (fun _ => True) q

def Sen.exact (p : A.Pred) (w : List A.base.Lb) (rs : List R) (q : A.Pred) : Sen R A :=
  .check p w (· = rs) q

def Sen.map (f : A ⟶ B) : Sen R A → Sen R B
  | .check p w k q => .check (f.pred p) (w.map f.base.lb) k (f.pred q)
  | .lts φ => .lts (φ.map f.base)

/-- Translate a test on coarse replies into a test on more detailed replies. -/
def Sen.pull (g : T → R) : Sen R A → Sen T A
  | .check p w k q => .check p w (fun rs => k (rs.map g)) q
  | .lts φ => .lts φ

/-- The readout is indexed by the post-state and used only on success.
For a named Maurer action it reads the reply cell in the resulting state. -/
structure Model (R : Type) (A : Sig) where
  S : Type
  name : A.base.St → S
  pred : A.Pred → S → Prop
  step : MaurerWP.Model A.base.Lb S
  read : A.base.Lb → S → R

namespace Model

abbrev reduct (f : A ⟶ B) (M : Model R B) : Model R A where
  S := M.S
  name := M.name ∘ f.base.st
  pred := M.pred ∘ f.pred
  step := M.step ∘ f.base.lb
  read := M.read ∘ f.base.lb

abbrev observe (g : T → R) (M : Model T A) : Model R A :=
  { M with read := fun a s => g (M.read a s) }

/-- The graph of defined steps. An undefined input contributes no edge. -/
def graph (M : Model R A) : Inst.Model A.base :=
  ⟨M.S, ⟨fun s a t => M.step a s = some t⟩, M.name⟩

/-- UB anywhere in the word yields no completed observation. -/
def run (M : Model R A) : List A.base.Lb → M.S → Option (M.S × List R)
  | [], s => some (s, [])
  | a :: w, s => (M.step a s).bind fun t =>
      (M.run w t).map fun z => (z.1, M.read a t :: z.2)

end Model

/-- Every input satisfying the precondition must produce an accepted trace
and a final state satisfying the postcondition. -/
def Sat (M : Model R A) : Sen R A → Prop
  | .check p w k q => ∀ s, M.pred p s →
      ∃ t rs, M.run w s = some (t, rs) ∧ k rs ∧ M.pred q t
  | .lts φ => Inst.Sat M.graph φ

end Silmaril.Automata.MaurerInstitution
