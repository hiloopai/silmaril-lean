module

public import Silmaril.Logic.ATP.Defs
public import Silmaril.Logic.Consequence.Derivation.Defs
public import Silmaril.Logic.Egg.Core.Explanation
public import Silmaril.Logic.Institution.Examples.FirstOrder
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Silmaril.Logic.ATP.Superposition

open Silmaril.Consequence Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Egg.Core

variable {S : FOL.Signature} {k : Nat} {Γ : Fin k → S.S}

/-- Atoms carry the scope and sorts of their arguments in their types. -/
inductive Atom (S : FOL.Signature) {k : Nat} (Γ : Fin k → S.S) where
  | eq {s : S.S} (lhs rhs : EQ.Term S.toSignature Γ s)
  | rel {n : Nat} {w : Fin n → S.S} (r : S.Rel n w)
      (args : ∀ i, EQ.Term S.toSignature Γ (w i))

abbrev Literal (S : FOL.Signature) {k : Nat} (Γ : Fin k → S.S) := Signed (Atom S Γ)

/-- One disjunction with ordered literal occurrences, including repetitions. -/
abbrev Clause (S : FOL.Signature) {k : Nat} (Γ : Fin k → S.S) := List (Literal S Γ)

def Atom.toFormula : Atom S Γ → FOL.Formula S Γ
  | .eq t u => .eq t u
  | .rel r args => .rel r args

def Atom.Holds (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i)) (p : Atom S Γ) : Prop :=
  p.toFormula.Holds M a

def literalFormula : Literal S Γ → FOL.Formula S Γ
  | .pos p => p.toFormula
  | .neg p => .not p.toFormula

/-- Disjunction in the institution's primitive connective basis. -/
def disj (p q : FOL.Formula S Γ) : FOL.Formula S Γ := .not (.and (.not p) (.not q))

def Clause.toMatrix : Clause S Γ → FOL.Formula S Γ
  | [] => .not .tt
  | l :: ls => disj (literalFormula l) (Clause.toMatrix ls)

/-- Read a typed clausal matrix. A successful result certifies that the input consists
of signed atoms, disjunctions in the displayed encoding, and possibly falsity. -/
def decode : FOL.Formula S Γ → Option (Clause S Γ)
  | .eq t u => some [.pos (.eq t u)]
  | .rel r args => some [.pos (.rel r args)]
  | .not (.eq t u) => some [.neg (.eq t u)]
  | .not (.rel r args) => some [.neg (.rel r args)]
  | .not .tt => some []
  | .not (.and (.not p) (.not q)) => (decode p).bind fun c => (decode q).map (c ++ ·)
  | _ => none

def Clause.SatAt (M : FOL.Structure S) (a : ∀ i, M.carrier (Γ i))
    (c : Clause S Γ) : Prop :=
  Gentzen.Clausal.ClauseSat (Gentzen.signedSat fun (a : ∀ i, M.carrier (Γ i)) p =>
    Atom.Holds M a p) a c

/-- Quantify all declared coordinates, removing index zero at each step. -/
def universalClosure : {k : Nat} → {Γ : Fin k → S.S} → FOL.Formula S Γ → FOL.Sentence S
  | 0, Γ, p => ⟨Γ, p⟩
  | _ + 1, Γ, p => universalClosure (.all (Γ := Γ ∘ Fin.succ) rfl p)

/-- Derivation judgments package each clause with its own variable context. -/
structure ClosedClause (S : FOL.Signature) where
  arity : Nat
  ctx : Fin arity → S.S
  literals : Clause S ctx

def ClosedClause.Holds (M : FOL.Structure S) (c : ClosedClause S) : Prop :=
  ∀ a : ∀ i, M.carrier (c.ctx i), c.literals.SatAt M a

def ClosedClause.toSentence (c : ClosedClause S) : FOL.Sentence S :=
  universalClosure c.literals.toMatrix

abbrev GroundTerm (S : FOL.Signature) (s : S.S) :=
  EQ.Term S.toSignature (Fin.elim0 : Fin 0 → S.S) s

/-- Close a clause with no variables. In particular, the ground empty clause is false. -/
def ground (c : Clause S (Fin.elim0 : Fin 0 → S.S)) : ClosedClause S := ⟨0, _, c⟩

inductive Rule where
  | intoDisequality
  | equalityResolution

/-- The order relation supplies two comparisons on the instantiated terms. The rules
cover a positive unit equality into one immediate argument of a ground unit
disequality, followed by the reflexive case of ground equality resolution. -/
inductive Step (gt : ∀ {s}, GroundTerm S s → GroundTerm S s → Prop) :
    Rule → List (ClosedClause S) → ClosedClause S → Prop where
  | intoDisequality {k n : Nat} {Γ : Fin k → S.S} {w : Fin n → S.S} {s : S.S}
      (op : S.Op n w s) (i : Fin n) (args : ∀ j, GroundTerm S (w j))
      (lhs rhs : EQ.Term S.toSignature Γ (w i)) (other : GroundTerm S s)
      (σ : ∀ j, GroundTerm S (Γ j))
      (sourceOrder : gt (Pattern.instantiate σ lhs) (Pattern.instantiate σ rhs))
      (targetOrder : gt (.app op (Function.update args i (Pattern.instantiate σ lhs))) other) :
      Step gt .intoDisequality
        [⟨k, Γ, [.pos (.eq lhs rhs)]⟩,
          ground [.neg (.eq (.app op (Function.update args i (Pattern.instantiate σ lhs))) other)]]
        (ground [.neg (.eq (.app op (Function.update args i (Pattern.instantiate σ rhs))) other)])
  | equalityResolution {s : S.S} (t : GroundTerm S s) :
      Step gt .equalityResolution [ground [.neg (.eq t t)]] (ground [])

def calculus (gt : ∀ {s}, GroundTerm S s → GroundTerm S s → Prop) :
    DerivationSystem (ClosedClause S) where
  Rule := Rule
  Instance := Step gt

end Silmaril.Logic.ATP.Superposition
