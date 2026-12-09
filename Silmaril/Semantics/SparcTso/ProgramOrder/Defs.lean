module

public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Mathlib.Order.SetNotation

/-!
# SPARC TSO: the language and its program-order denotation

Kavanagh–Brookes (arXiv:1711.00931v4) §3.1 and §3.2.

The paper's integer and boolean expressions use an open-ended family of
operators (`e₁ + e₂ | e₁ * e₂ | ⋯`, `e₁ = e₂ | e₁ < e₂ | b₁ ∨ b₂ | ⋯`). Here
the syntax carries the operator's meaning directly: `VExp.bin f` and
`BExp.rel r` and `BExp.conn f`, applied to the operand values as in
`v₁ ⊙ v₂`. Values are an arbitrary type `Val` (the paper uses the integers in
examples).

`Ppo` gives each phrase its set of program-order pomsets. Pomsets are concrete
structures with carriers in `Type`; the paper's sets are taken up to isomorphism
(`Pomset.Iso`). The paper additionally identifies program orders that agree after
deleting finitely many `δ` actions; that identification is the explicit relation
`SkipEquiv` below rather than a quotient built into these sets.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

/-- Integer expressions `e ::= v | x | e₁ ⊙ e₂`. -/
inductive VExp (Loc : Type v) (Val : Type w) where
  | val (v : Val)
  | var (x : Loc)
  | bin (op : Val → Val → Val) (e₁ e₂ : VExp Loc Val)

/-- Boolean expressions `b ::= true | false | ¬b | e₁ ⊙ e₂ | b₁ ⊙ b₂`. -/
inductive BExp (Loc : Type v) (Val : Type w) where
  | lit (b : Bool)
  | not (b : BExp Loc Val)
  | rel (r : Val → Val → Bool) (e₁ e₂ : VExp Loc Val)
  | conn (op : Bool → Bool → Bool) (b₁ b₂ : BExp Loc Val)

/-- Commands `c ::= skip | x := e | c₁;c₂ | c₁ ∥ c₂ | if b then c₁ else c₂ | while b do c`. -/
inductive Cmd (Loc : Type v) (Val : Type w) where
  | skip
  | assign (x : Loc) (e : VExp Loc Val)
  | seq (c₁ c₂ : Cmd Loc Val)
  | par (c₁ c₂ : Cmd Loc Val)
  | ite (b : BExp Loc Val) (c₁ c₂ : Cmd Loc Val)
  | whileDo (b : BExp Loc Val) (c : Cmd Loc Val)

/-- Pomsets over TSO actions with carriers in `Type`. -/
abbrev TPomset (Loc : Type v) (Val : Type w) := Pomset.{0} (Act Loc Val)

open Pomset

/-- Pointwise sequential composition of sets of pomsets, `S₁;S₂`. -/
def seqSet (S₁ S₂ : Set (TPomset Loc Val)) : Set (TPomset Loc Val) :=
  {P | ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, P = seq P₁ P₂}

/-- Pointwise parallel composition of sets of pomsets, `S₁ ∥ S₂`. -/
def parSet (S₁ S₂ : Set (TPomset Loc Val)) : Set (TPomset Loc Val) :=
  {P | ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, P = par P₁ P₂}

/-- `P_PO(e)` for integer expressions. -/
def VExp.ppo : VExp Loc Val → Set (TPomset Loc Val × Val)
  | .val v => {(single .skip, v)}
  | .var x => {p | ∃ v, p = (single (.read x v), v)}
  | .bin op e₁ e₂ =>
      {p | ∃ P₁ v₁ P₂ v₂, (P₁, v₁) ∈ e₁.ppo ∧ (P₂, v₂) ∈ e₂.ppo ∧ p = (par P₁ P₂, op v₁ v₂)}

/-- `P_PO(b)` for boolean expressions. -/
def BExp.ppo : BExp Loc Val → Set (TPomset Loc Val × Bool)
  | .lit b => {(single .skip, b)}
  | .not b => {p | ∃ P b', (P, b') ∈ b.ppo ∧ p = (P, !b')}
  | .rel r e₁ e₂ =>
      {p | ∃ P₁ v₁ P₂ v₂, (P₁, v₁) ∈ e₁.ppo ∧ (P₂, v₂) ∈ e₂.ppo ∧ p = (par P₁ P₂, r v₁ v₂)}
  | .conn op b₁ b₂ =>
      {p | ∃ P₁ v₁ P₂ v₂, (P₁, v₁) ∈ b₁.ppo ∧ (P₂, v₂) ∈ b₂.ppo ∧ p = (par P₁ P₂, op v₁ v₂)}

/-- `P_true(b)` and `P_false(b)`: the pomsets of `b` yielding the given value. -/
def BExp.ppoAt (b : BExp Loc Val) (t : Bool) : Set (TPomset Loc Val) :=
  {P | (P, t) ∈ b.ppo}

/-- Finite unrollings `I⁰(b,c) = P_false(b)`, `Iⁿ⁺¹(b,c) = P_true(b);P_PO(c);Iⁿ(b,c)`. -/
def unrollPo (b : BExp Loc Val) (C : Set (TPomset Loc Val)) : ℕ → Set (TPomset Loc Val)
  | 0 => b.ppoAt false
  | n + 1 => seqSet (b.ppoAt true) (seqSet C (unrollPo b C n))

/-- The infinite unrolling `I^ω(b,c)`: ω-fold sequential compositions of
`P_true(b);P_PO(c)` pomsets. -/
def unrollOmegaPo (b : BExp Loc Val) (C : Set (TPomset Loc Val)) : Set (TPomset Loc Val) :=
  {P | ∃ B K : ℕ → TPomset Loc Val, (∀ n, B n ∈ b.ppoAt true) ∧ (∀ n, K n ∈ C) ∧
    P = omegaSeq fun n => seq (B n) (K n)}

/-- `P_PO(c)` for commands. -/
def Cmd.ppo : Cmd Loc Val → Set (TPomset Loc Val)
  | .skip => {single .skip}
  | .assign x e => {P | ∃ Q v, (Q, v) ∈ e.ppo ∧ P = Pomset.seq Q (single (.write x v))}
  | .seq c₁ c₂ => seqSet c₁.ppo c₂.ppo
  | .par c₁ c₂ => parSet c₁.ppo c₂.ppo
  | .ite b c₁ c₂ => seqSet (b.ppoAt true) c₁.ppo ∪ seqSet (b.ppoAt false) c₂.ppo
  | .whileDo b c => (⋃ n, unrollPo b c.ppo n) ∪ unrollOmegaPo b c.ppo

/-! ## `δ`-identification (§3.2) -/

/-- `Q` is obtained from `P` by deleting a finite set of `δ` events (up to `Iso`). -/
def DeletesSkips (P Q : TPomset Loc Val) : Prop :=
  ∃ S : Set P.E, Finite S ∧ (∀ e ∈ S, P.label e = .skip) ∧
    Nonempty (Iso (P.induced fun e => e ∉ S) Q)

/-- The paper's identification: `P` and `P'` are identified when some *non-empty*
pomset `P_δ` is obtained from each of them by deleting finitely many `δ` actions. -/
def SkipEquiv (P P' : TPomset Loc Val) : Prop :=
  ∃ R : TPomset Loc Val, Nonempty R.E ∧ DeletesSkips P R ∧ DeletesSkips P' R

end Silmaril.Semantics.SparcTso
