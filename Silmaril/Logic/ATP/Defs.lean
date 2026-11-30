module

public import Silmaril.Logic.Institution.Solving.Defs
public import Silmaril.Logic.Consequence.Gentzen.Clausal.Defs
public import Silmaril.Logic.Consequence.Gentzen.Core.Thms

@[expose] public section

/-!
# ATP problem conventions

A presentation fixes the signature and background theory. The local assertions
are finite. A satisfiability query asks about those assertions in the given
model class. A theorem query asks whether every such model satisfies its goal.
The refutation form adds the negated goal only for theorem queries.
-/

namespace Silmaril.Logic.ATP

open CategoryTheory Silmaril.Consequence
open Institution

universe u v w m₁ m₂ a b i

/-- The two interpretations of the assertions supplied to a solver. -/
inductive Goal (Sentence : Type w) where
  | satisfiability
  | theoremhood (conclusion : Sentence)

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

/-- The source problem, independent of clausification and proof evidence. -/
structure Problem (P : Presentation I) where
  assumptions : List (I.obj P.sig).Sen
  goal : Goal (I.obj P.sig).Sen

namespace Problem

variable {P : Presentation I}

def localSentences (p : Problem P) : Set (I.obj P.sig).Sen := {φ | φ ∈ p.assumptions}

/-- The judgment established by refuting the problem. -/
def Valid (p : Problem P) : Prop :=
  match p.goal with
  | .satisfiability => P.Unsatisfiable p.localSentences
  | .theoremhood φ => P.Entails p.localSentences φ

/-- The exact sentence set presented for refutation, including the background. -/
def refutation (p : Problem P) (neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen) :
    Set (I.obj P.sig).Sen :=
  match p.goal with
  | .satisfiability => P.axioms ∪ p.localSentences
  | .theoremhood φ => insert (neg φ) (P.axioms ∪ p.localSentences)

/-- For theorem queries every countermodel must satisfy the chosen negation.
A satisfiability query needs no negation law. -/
def NegationComplete (p : Problem P) (neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen) : Prop :=
  match p.goal with
  | .satisfiability => True
  | .theoremhood φ => ∀ M, ¬ (I.obj P.sig).Sat M φ → (I.obj P.sig).Sat M (neg φ)

/-- For theorem queries a model of the chosen negation must falsify the goal. -/
def NegationSound (p : Problem P) (neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen) : Prop :=
  match p.goal with
  | .satisfiability => True
  | .theoremhood φ => ∀ M, (I.obj P.sig).Sat M (neg φ) → ¬ (I.obj P.sig).Sat M φ

end Problem

/-- A finite conjunction of disjunctions of signed atoms. -/
abbrev Clauses (Atom : Type u) := List (List (Signed Atom))

/-- A sound clausal presentation of the refutation form. Each source model of
that form must satisfy all emitted clauses under its interpretation of atoms.
This includes the effect of the background theory on source countermodels. -/
def clausalReduction {P : Presentation I}
    {neg : (I.obj P.sig).Sen → (I.obj P.sig).Sen}
    {Input : Type i} {Atom : Type a} {ClauseInput : Type b}
    (source : Input → Problem P) (interpret : (I.obj P.sig).Mod → Atom → Prop)
    (clauses : ClauseInput → Clauses Atom) (emit : Input → ClauseInput)
    (preserves : ∀ i M, M ∈ (I.obj P.sig).modelsOf ((source i).refutation neg) →
      Gentzen.Clausal.CnfSat (Gentzen.signedSat interpret) M (clauses (emit i))) :
    SoundReduction (fun i => (I.obj P.sig).Unsatisfiable ((source i).refutation neg))
      (fun q => Gentzen.Clausal.CnfUnsat (Gentzen.signedSat interpret) (clauses q)) :=
  SoundReduction.ofFunction emit fun p h ⟨M, hM⟩ => h M (preserves p M hM)

end Silmaril.Logic.ATP
