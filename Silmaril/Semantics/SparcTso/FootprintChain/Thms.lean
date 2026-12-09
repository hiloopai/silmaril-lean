module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms
public import Silmaril.Semantics.SparcTso.Execution.Thms

/-!
# SPARC TSO: Cor. 3.7 in the executions vocabulary

`Execution` describes chains by `chainFp`/`chainEnv` and proves the `⊇` half
`FP.of_chain`. These are `linFp` and `E₀;linEnv` of the footprint development, so
Cor. 3.7 (`pomsetFp_lin`) supplies the `⊆` half: `FP.chain_inv` and `FP.chain_iff`.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem chainFp_eq_linFp [DecidableEq Loc] :
    ∀ l : List (Act Loc Val × List (Loc × Val)), chainFp l = linFp l
  | [] => rfl
  | (a, E) :: r => by simp only [chainFp, linFp, chainFp_eq_linFp r]

theorem chainEnv_eq {P : Pomset.{u} (Act Loc Val)} (E₀ : List (Loc × Val))
    (segs : List (P.E × List (Loc × Val))) : chainEnv E₀ segs = E₀.map .inr ++ linEnv segs := by
  unfold chainEnv
  congr 1
  induction segs with
  | nil => rfl
  | cons p segs ih =>
    obtain ⟨e, E⟩ := p
    simp only [List.flatMap_cons, linEnv, ih, List.cons_append]

variable [DecidableEq Loc]

/-- Cor. 3.7, `⊆`: chain inversion. -/
theorem FP.chain_inv {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (E₀ : List (Loc × Val)) {s : Footstep Loc Val}
    (h : FP P (chainEnv E₀ segs) s) :
    s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2))) := by
  have : s ∈ pomsetFp P (E₀.map .inr ++ linEnv segs) := by rw [← chainEnv_eq]; exact h
  rw [pomsetFp_lin segs hne hpw hall E₀] at this
  rwa [chainFp_eq_linFp]

/-- Cor. 3.7 in the executions vocabulary: `⊇` is `FP.of_chain`, `⊆` is `FP.chain_inv`. -/
theorem FP.chain_iff {P : Pomset.{u} (Act Loc Val)} (segs : List (P.E × List (Loc × Val)))
    (hne : segs ≠ []) (hpw : (segs.map Prod.fst).Pairwise P.lt)
    (hall : ∀ e, e ∈ segs.map Prod.fst) (E₀ : List (Loc × Val)) (s : Footstep Loc Val) :
    FP P (chainEnv E₀ segs) s ↔
      s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2))) :=
  ⟨FP.chain_inv segs hne hpw hall E₀, FP.of_chain segs hne hpw hall E₀ s⟩

end Silmaril.Semantics.SparcTso
