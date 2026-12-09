module

public import Silmaril.Semantics.SparcTso.Phased.Defs
import Silmaril.Proofs.Semantics.SparcTso.Phased.Basic
import Silmaril.Proofs.Semantics.SparcTso.Phased.Termination

/-!
# SPARC TSO phased executions: the two readings of `P_E(σ)`

Kavanagh–Brookes (arXiv:1711.00931v4) §3.6, over an abstract finite execution
relation `Exec` and state update `upd`. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Phased.Basic`.

* The sequence reading implies the literal coinductive one
  (`phasedFrom_of_phasedSeq`).
* Correction: the paper remarks that all pomsets in `P_E(σ)` are linear and have
  the finite height property. Read literally (greatest fixed point, pomsets up to
  `Iso`), `P_E(σ)` also contains `ω·2`-ordered pomsets `α₀ α₁ … · β₀ β₁ …` whenever an
  infinite chain `α` from `σ` exists, with `β` arbitrary: unfolding never reaches
  `β` (`phasedFrom_omegaTwo`). They violate the finite height property
  (`not_finiteHeight_omegaTwo`). The sequence reading `PhasedSeq` excludes them.
* For the sequence reading the paper's claims hold: `E` is linear with finite
  height and valid phases (`PhasedSeq.isLinear`, `PhasedSeq.finiteHeight`,
  `PhasedSeq.validPhase`), `π₂(E)` satisfies the termination axiom
  (`PhasedSeq.terminationAxiom`), `E` is finite exactly when `π₂(E)` is, provided
  valid phases are non-empty (`PhasedSeq.finite_iff_proj`), and a single valid
  phase is a phased execution with `π₂` its pomset (`PhasedSeq.single`,
  `projSingle`).
-/

public section

namespace Silmaril.Semantics.SparcTso.Phased

universe v w s

variable {Loc : Type v} {Val : Type w} {S : Type s}
variable (Exec : TPomset Loc Val → Set (S × S)) (upd : S → S → S)

theorem phasedFrom_of_phasedSeq {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    PhasedFrom Exec upd σ E :=
  Proofs.Semantics.SparcTso.Phased.phasedFrom_of_phasedSeq Exec upd h

/-- Any infinite chain from `σ`, followed by arbitrary phases, is in the literal `P_E(σ)`. -/
theorem phasedFrom_omegaTwo {σ : S} {α : ℕ → Triple Loc Val S} (hα : Chain Exec upd σ α)
    (β : ℕ → Triple Loc Val S) : PhasedFrom Exec upd σ (omegaTwo α β) :=
  Proofs.Semantics.SparcTso.Phased.phasedFrom_omegaTwo Exec upd hα

/-- Such pomsets violate the finite height property. -/
theorem not_finiteHeight_omegaTwo (α β : ℕ → Triple Loc Val S) :
    ¬ (omegaTwo α β).FiniteHeight :=
  Proofs.Semantics.SparcTso.Phased.not_finiteHeight_omegaTwo α β

theorem PhasedSeq.validPhase {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E)
    (e : E.E) : ValidPhase Exec (E.label e) :=
  Proofs.Semantics.SparcTso.Phased.labels_valid Exec upd h e

theorem PhasedSeq.isLinear {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    E.IsLinear :=
  (Proofs.Semantics.SparcTso.Phased.linear_finiteHeight Exec upd h).1

theorem PhasedSeq.finiteHeight {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E) :
    E.FiniteHeight :=
  (Proofs.Semantics.SparcTso.Phased.linear_finiteHeight Exec upd h).2

/-- `π₂(E)` satisfies the termination axiom (sequence reading). -/
theorem PhasedSeq.terminationAxiom {σ : S} {E : EPomset Loc Val S}
    (h : PhasedSeq Exec upd σ E) : TerminationAxiom (proj E) :=
  Proofs.Semantics.SparcTso.Phased.terminationAxiom_of_phasedSeq Exec upd h

theorem PhasedSeq.finite_iff_proj {σ : S} {E : EPomset Loc Val S} (h : PhasedSeq Exec upd σ E)
    (hne : ∀ t, ValidPhase Exec t → Nonempty t.2.1.E) : Finite E.E ↔ Finite (proj E).E :=
  Proofs.Semantics.SparcTso.Phased.finite_iff_proj Exec upd h hne

theorem PhasedSeq.single {σ : S} {P : TPomset Loc Val} {τ : S} (hv : ValidPhase Exec (σ, P, τ)) :
    PhasedSeq Exec upd σ (Pomset.single.{0} (σ, P, τ)) :=
  Proofs.Semantics.SparcTso.Phased.phasedSeq_single Exec upd hv

omit Exec upd in
/-- `π₂({t}) ≅ t.P`. -/
def projSingle (t : Triple Loc Val S) : Pomset.Iso (proj (Pomset.single.{0} t)) t.2.1 :=
  Proofs.Semantics.SparcTso.Phased.projSingle t

end Silmaril.Semantics.SparcTso.Phased
