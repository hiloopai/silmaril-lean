module

public import Silmaril.Semantics.SparcTso.Buffered.Defs

/-!
# SPARC TSO: infinite and phased executions (§3.6)

Kavanagh–Brookes (arXiv:1711.00931v4) §3.6. Phased executions chain finite
executions of finite pomsets. They are stated here over an abstract notion of
finite execution: a state type `S`, a relation `Exec P ⊆ S × S` of initial/final
states of finite TSO pomsets, and the state update `upd σ τ` (the paper's `σ[τ]`).
The paper's instance is `S = Σ` (buffered states), `Exec` the TSO executions of §3.4
and `upd` its state update; that instance is supplied by the §3.4 executions once
they land.

* `TerminationAxiom P`: the SPARC termination axiom (SPARC v8 manual p. 283) as the
  paper states it: for every write `w` to `x` and every infinite `<_P`-increasing
  sequence of reads from `x`, some read is above `w`.
* `PhasedFrom Exec upd σ E`: the paper's coinductive `E ∈ P_E(σ)`, read literally
  as the greatest fixed point of its two clauses, with pomsets identified up to
  `Iso` (as §2.1 identifies all pomsets).
* `PhasedSeq Exec upd σ E`: the reading in which `E` is, up to `Iso`, the linear
  pomset of a finite non-empty or an ω-indexed chain of executions.
* `proj E` is `π₂(E)`, flattening the pomsets in the labels of `E`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe v w s

variable {Loc : Type v} {Val : Type w}

open Pomset

/-- The SPARC termination axiom. -/
def TerminationAxiom (P : TPomset Loc Val) : Prop :=
  ∀ (wr : P.E) (x : Loc) (v : Val), P.label wr = .write x v →
    ∀ r : ℕ → P.E, (∀ i, ∃ u, P.label (r i) = .read x u) → (∀ i, P.lt (r i) (r (i + 1))) →
      ∃ j, P.lt wr (r j)

namespace Phased

variable {S : Type s}

/-- An execution phase `(σ, P, τ)`. -/
abbrev Triple (Loc : Type v) (Val : Type w) (S : Type s) := S × TPomset Loc Val × S

/-- Pomsets of execution phases. -/
abbrev EPomset (Loc : Type v) (Val : Type w) (S : Type s) := Pomset.{0} (Triple Loc Val S)

variable (Exec : TPomset Loc Val → Set (S × S)) (upd : S → S → S)

/-- A phase is valid: its pomset is finite and its states are an execution of it. -/
def ValidPhase (t : Triple Loc Val S) : Prop := Finite t.2.1.E ∧ (t.1, t.2.2) ∈ Exec t.2.1

/-- One unfolding of the two clauses defining `P_E(σ)`, relative to `R`. -/
def PhaseStep (R : S → EPomset Loc Val S → Prop) (σ : S) (E : EPomset Loc Val S) : Prop :=
  (∃ P τ, ValidPhase Exec (σ, P, τ) ∧ Nonempty (Iso E (single.{0} (σ, P, τ)))) ∨
    ∃ P τ E', ValidPhase Exec (σ, P, τ) ∧ R (upd σ τ) E' ∧
      Nonempty (Iso E (seq (single (σ, P, τ)) E'))

/-- `E ∈ P_E(σ)`: the greatest fixed point of `PhaseStep`. -/
def PhasedFrom (σ : S) (E : EPomset Loc Val S) : Prop :=
  ∃ R : S → EPomset Loc Val S → Prop, (∀ σ E, R σ E → PhaseStep Exec upd R σ E) ∧ R σ E

/-- A chain of valid phases starting from `σ`. -/
def Chain (σ : S) (t : ℕ → Triple Loc Val S) : Prop :=
  (t 0).1 = σ ∧ ∀ i, ValidPhase Exec (t i) ∧ (t (i + 1)).1 = upd (t i).1 (t i).2.2

/-- A finite chain of valid phases starting from `σ`. -/
def ListChain : S → List (Triple Loc Val S) → Prop
  | _, [] => False
  | σ, [t] => t.1 = σ ∧ ValidPhase Exec t
  | σ, t :: t' :: ts => t.1 = σ ∧ ValidPhase Exec t ∧ ListChain (upd t.1 t.2.2) (t' :: ts)

/-- The sequence reading of `P_E(σ)`: a finite or ω-indexed chain of phases. -/
def PhasedSeq (σ : S) (E : EPomset Loc Val S) : Prop :=
  (∃ ts, ListChain Exec upd σ ts ∧ Nonempty (Iso E (ofList ts))) ∨
    ∃ t, Chain Exec upd σ t ∧ Nonempty (Iso E (ofStream t))

/-- `α₀ α₁ … · β₀ β₁ …`, an `ω·2`-ordered pomset of phases. -/
def omegaTwo (α β : ℕ → Triple Loc Val S) : EPomset Loc Val S := concat (ofStream α) (ofStream β)

end Phased

/-- `P₁;…;Pₙ` (with `[] ↦ ∅`). -/
def Phased.seqList : List (TPomset Loc Val) → TPomset Loc Val
  | [] => empty
  | P :: Ps => seq P (seqList Ps)

/-- `π₂(E)`: the TSO pomset underlying a pomset of phases. -/
def Phased.proj {S : Type s} (E : Phased.EPomset Loc Val S) : TPomset Loc Val :=
  flatten (relabel (fun t => t.2.1) E)

end Silmaril.Semantics.SparcTso
