module

public import Silmaril.SSA.BasePreservation.RootBeta.Defs
import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Projection
import Silmaril.Proofs.SSA.BasePreservation.RootBeta.Parallel

/-!
# Root value and projection β with unrestricted derivations

New results on Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-root-beta.md`.
-/

public section

namespace SSA.BasePreservation.RootBeta

open Nom Ref SSA.Std BaseStructure SepAlg
open Escape (Proven)

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)} {Γ Δ : Ctx sig}
  {A : sig.Ty} {l k k' : sig.LTy} {L : LTyR (model N) Γ l} {μ : Mode} {ε : Fx}

/-! ## All contracts, standard heap effects -/

section
variable {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}

/-- Specialize a lambda at the requested entry effect. The proof may
combine entries or transfer effects to the lambda. -/
theorem apply_lam {P : Assn (model N) (A :: Γ)} {φ : Fx} {r : RTm (model N) (A :: Γ) l .reg}
    (d : Der S (HeapTypicality.effects N) (.lab μ L (.lam r) (.arr A P φ))) (v : Tm sig .pure Γ A) :
    Der S (HeapTypicality.effects N) (.reg μ L (r.subst₁ v) (P.subst v) φ) :=
  Proofs.apply_lam d v

/-- Each step also belongs to the earlier contextual relation. -/
theorem ValueStep.toContract (b : ValueStep r s) : Contract r s := Proofs.at_root b

/-- Keep every part of the original typing and derive the equation. -/
theorem ValueStep.contract (b : ValueStep r s) (d : Der S (HeapTypicality.effects N) (.reg μ L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg μ L s P ε) ∧
      Der S (HeapTypicality.effects N) (.eqReg L r s P) :=
  Proofs.contract b d

end

section
variable {M : LTyR (model N) Γ k} {K : LTyR (model N) Γ k'}
  {s t : RTm (model N) Γ l (.lab k)} {u : RTm (model N) Γ l (.lab k')}

/-- Pair inversion preserves the exact label entries and grades. -/
theorem pair_iff :
    Der S (HeapTypicality.effects N) (.lab μ L (.pair s u) (.prod M K)) ↔
      Der S (HeapTypicality.effects N) (.lab μ L s M) ∧ Der S (HeapTypicality.effects N) (.lab μ L u K) :=
  Proofs.pair_iff

/-- Eliminate either projection of a pair. -/
theorem project (b : LabBeta s t) (hp : projection s) (d : Der S (HeapTypicality.effects N) (.lab μ L s M)) :
    Der S (HeapTypicality.effects N) (.lab μ L t M) ∧
      Der S (HeapTypicality.effects N) (.eqLab L s t M) :=
  Proofs.project b hp d

/-- Introduce either projection. The discarded component is unrestricted. -/
theorem expand (b : LabBeta s t) (hp : projection s) (d : Der S (HeapTypicality.effects N) (.lab μ L t M)) :
    Der S (HeapTypicality.effects N) (.lab μ L s M) ∧
      Der S (HeapTypicality.effects N) (.eqLab L s t M) :=
  Proofs.expand b hp d

end

/-! ## Through nested parallel nodes, with the standard contracts -/

variable {P : Assn (model N) Γ} {r s : RTm (model N) Γ l .reg}

/-- The computation trees coincide, also on inputs outside the precondition. -/
theorem InParallel.tree (h : InParallel r s) (γ : (model N).env Γ) : r.den γ = s.den γ :=
  Proofs.tree h γ

theorem InParallel.substitute (h : InParallel r s) (σ : Subst Γ Δ) : InParallel (r.subst σ) (s.subst σ) :=
  Proofs.substitute h σ

/-- Retype after any such pass, without asserting parallel equation congruence. -/
theorem InParallel.retype (b : InParallel r s) (d : Proven (.reg μ L r P ε)) : Proven (.reg μ L s P ε) :=
  Proofs.parallel b d

/-! ## Reverse value steps -/

namespace Test

theorem step (i : Form) : ValueStep (redex N i) (reduced N) := Proofs.step i

theorem total : Proven (.reg .tot (.arr .unit .top .one) (reduced N) .emp Fx.one) := Proofs.total

/-- Every mode, exit, specification and effect algebra fails at an inhabited entry. -/
theorem no_typing {H : EffAlg (model N)} (i : Form) (m : Mode) (L : LTyR (model N) [] (.arr .unit))
    (P : Assn (model N) []) (hp : ∃ γ w, w ∈ P.sat γ) (ε : H.E []) :
    ¬ Der S H (.reg m L (redex N i) P ε) :=
  Proofs.no_typing i m L P hp ε

/-- Both spellings satisfy the semantic thread predicate, but only
the contracted spelling admits a typing in either thread position. -/
theorem beside (left : Bool) (i : Form) :
    let L := LTyR.arr (I := model N) .unit .top .one
    (redex N i).Thr ∧ (reduced N).Thr ∧
      Proven (.reg .part L (Parallel.beside left (reduced N)) .emp Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (Parallel.beside left (redex N i)) .emp ε) :=
  Proofs.beside left i

end Test
end SSA.BasePreservation.RootBeta
