module

public import Silmaril.Semantics.SparcTso.Phased.Thms
public import Silmaril.Semantics.SparcTso.Execution.Defs
import Silmaril.Proofs.Semantics.SparcTso.Phased.Tso
import Silmaril.Proofs.Semantics.SparcTso.Phased.Item4

/-!
# SPARC TSO phased executions: the TSO instance (§3.6)

Kavanagh–Brookes (arXiv:1711.00931v4) §3.6 with the TSO executions `Exec` of §3.4
and the state update `BState.upd` (`TsoPhasedSeq`, the sequence reading). Write
`E ∈ P_E(P)` for `TsoPhasedSeq σ E` with `π₂(E) ≅ P`. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Phased.Tso`.

* Items 1 and 2 of the paper's proposition: `E` is finite exactly when `P` is
  (`tso_finite_of_proj`, `tso_proj_finite`). TSO executions exist only for
  non-empty pomsets (`Exec.nonempty`), which item 1 needs.
* Item 3: for `(σ, τ) ∈ Exec(P)`, `{(σ, P, τ)} ∈ P_E(P)` (`tso_single`).
* `π₂(E)` satisfies the termination axiom (`tso_terminationAxiom`).

* Item 4, corrected: for a finite chain `{(σ₁,P₁,τ₁)};…;{(σₙ,Pₙ,τₙ)} ∈ P_E(P)`,
  `P ≅ P₁;…;Pₙ`, `σᵢ₊₁ = τᵢ`, and `(σ₁, τₙ) ∈ Exec(P)` (`tso_item4`). The paper
  writes `(σ₁,P₁,τ₂)` for the first phase and `σᵢ₊₁ = [σᵢ|τᵢ]` with final state
  `[σ₁|τ₁|…|τₙ]`; since each `τᵢ` is a final state, `[σᵢ|τᵢ] = τᵢ` and the final
  state is `τₙ`. The composition step is `Exec.seq` of the §3.4 executions.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe u v w

open Pomset

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- Only non-empty pomsets have TSO executions. -/
theorem Exec.nonempty {P : Pomset.{u} (Act Loc Val)} {r : BState Loc Val × BState Loc Val}
    (h : r ∈ Exec P) : Nonempty P.E :=
  Proofs.Semantics.SparcTso.Phased.exec_nonempty h

/-- `π₂(E)` satisfies the termination axiom. -/
theorem tso_terminationAxiom {σ : BState Loc Val} {E : Phased.EPomset Loc Val (BState Loc Val)}
    (h : TsoPhasedSeq σ E) : TerminationAxiom (Phased.proj E) :=
  Phased.PhasedSeq.terminationAxiom Exec BState.upd h

/-- Item 1: if `P` is finite, so is every `E ∈ P_E(P)`. -/
theorem tso_finite_of_proj {σ : BState Loc Val} {E : Phased.EPomset Loc Val (BState Loc Val)}
    {P : TPomset Loc Val} (h : TsoPhasedSeq σ E) (e : Iso (Phased.proj E) P) (hP : Finite P.E) :
    Finite E.E :=
  (Phased.PhasedSeq.finite_iff_proj Exec BState.upd h
    Proofs.Semantics.SparcTso.Phased.tso_validPhase_nonempty).2 ((finite_iff_of_iso e).2 hP)

/-- Item 2: if some `E ∈ P_E(P)` is finite, `P` is finite. -/
theorem tso_proj_finite {σ : BState Loc Val} {E : Phased.EPomset Loc Val (BState Loc Val)}
    {P : TPomset Loc Val} (h : TsoPhasedSeq σ E) (e : Iso (Phased.proj E) P) (hE : Finite E.E) :
    Finite P.E :=
  (finite_iff_of_iso e).1 ((Phased.PhasedSeq.finite_iff_proj Exec BState.upd h
    Proofs.Semantics.SparcTso.Phased.tso_validPhase_nonempty).1 hE)

/-- Item 3: `(σ, τ) ∈ Exec(P)` gives `{(σ, P, τ)} ∈ P_E(P)`. -/
theorem tso_single {σ τ : BState Loc Val} {P : TPomset Loc Val} (h : (σ, τ) ∈ Exec P) :
    TsoPhasedSeq σ (single.{0} (σ, P, τ)) ∧
      Nonempty (Iso (Phased.proj (single.{0} (σ, P, τ))) P) :=
  ⟨Phased.PhasedSeq.single Exec BState.upd ((Phased.validPhase_exec_iff _).2 h),
    ⟨Phased.projSingle (σ, P, τ)⟩⟩

/-- Consecutive TSO phases chain through final states: `σᵢ₊₁ = τᵢ`. -/
theorem tso_listChain_next {σ : BState Loc Val} {t t' : Phased.Triple Loc Val (BState Loc Val)}
    {ts : List (Phased.Triple Loc Val (BState Loc Val))}
    (h : Phased.ListChain Exec BState.upd σ (t :: t' :: ts)) : t'.1 = t.2.2 :=
  Proofs.Semantics.SparcTso.Phased.listChain_next h

/-- Item 4 (corrected): a finite chain of TSO phases from `σ` with `π₂ ≅ P` has
`P ≅ P₁;…;Pₙ` and `(σ, τₙ) ∈ Exec(P)`. -/
theorem tso_item4 {σ : BState Loc Val} {ts : List (Phased.Triple Loc Val (BState Loc Val))}
    {P : TPomset Loc Val} (h : Phased.ListChain Exec BState.upd σ ts)
    (e : Iso (Phased.proj (ofList ts)) P) (hne : ts ≠ []) :
    Nonempty (Iso P (Phased.seqList (ts.map fun t => t.2.1))) ∧
      (σ, (ts.getLast hne).2.2) ∈ Exec P :=
  Proofs.Semantics.SparcTso.Phased.item4 h e hne

end Silmaril.Semantics.SparcTso
