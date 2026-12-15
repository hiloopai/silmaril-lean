module

public import Silmaril.SSA.SSANesting.Typed.Defs
import Silmaril.Proofs.SSA.SSANesting.Typed.Interfaces

/-! Typed dominance derivations and liveness in ordinary SSA, following Neel Krishnaswami. -/

public section

namespace SSA.Ord.Iface

open Flow

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {D : P.KLab keep → Option (P.KLab keep)}

/-- All globally typed names resolve before any blocks are removed. -/
theorem flow_consistent (P : Iface S Γ L) : P.flow.Consistent :=
  Proofs.flow_consistent P

/-- (N1) The typed judgement enforces both local freshness and (N). -/
theorem nesting_of_derives (h : P.Derives keep D) :
    (P.flowOn keep).UseFresh ∧ (P.flowOn keep).Nesting :=
  Proofs.nesting_of_derives h

/-- (N2) These hypotheses construct a typed witness on the canonical tree. -/
theorem derives_nestingTree (hf : (P.flowOn keep).UseFresh) (h : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    P.Derives keep (P.flowOn keep).nestingTree :=
  Proofs.derives_nestingTree hf h hr

/-- (N1)–(N3) No derivation or acyclicity witness is needed for the test. -/
theorem derives_iff_live (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    (∃ D, P.Derives keep D) ↔ (P.flowOn keep).UseFresh ∧
      (P.flowOn keep).live none ⊆ (P.flowOn keep).inp ∧ (P.flowOn keep).Consistent :=
  Proofs.derives_iff_live hr

/-- (N3) The test for the full flat interface has no resolution premise. -/
theorem derives_all_iff_live (hr : ∀ b, P.flow.Reach (some b)) :
    (∃ D, P.Derives (fun _ => True) D) ↔ P.flow.UseFresh ∧ P.flow.live none ⊆ P.flow.inp :=
  Proofs.derives_all_iff_live hr

/-- (N2′) A typed derivation on the reachable labels, without a derivation on the full table. -/
theorem derives_reachable_nestingTree (hf : P.flow.UseFresh) (h : P.flow.live none ⊆ P.flow.inp) :
    P.flow.reachableFlow.Nesting ∧
      P.Derives (fun b => P.flow.Reach (some b)) P.flow.reachableFlow.nestingTree :=
  Proofs.derives_reachable_nestingTree hf h

/-- (N4) Both canonical trees support the typed judgement. -/
theorem canonical_typed_derivations (hf : (P.flowOn keep).UseFresh) (h : (P.flowOn keep).Nesting)
    (hr : ∀ b, (P.flowOn keep).Reach (some b)) :
    P.Derives keep (P.flowOn keep).nestingTree ∧
      ∃ T, P.Derives keep T ∧ ∀ b, (P.flowOn keep).IsIdom (T b) b :=
  Proofs.canonical_typed_derivations hf h hr

end SSA.Ord.Iface
