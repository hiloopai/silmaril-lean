module

public import Silmaril.SSA.RecordBasis.Defs
import Silmaril.Proofs.SSA.RecordBasis.NoDispatch
import Silmaril.Proofs.SSA.RecordBasis.Dispatch

/-! # The binary meet test on minimal footprints

New proofs for Neel Krishnaswami’s refined SSA. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RecordBasis

open Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {M U B : LTyR I Γ k}
    {h : RTm I Γ (.prod k k) (.lab k)} {γ : I.env Γ} {x : I.lab k} {p q f g w : W}

/-- A dispatcher that becomes the identity when its exits are folded must accept
both footprints at the same exit. It can use any instructions, loops and ghosts.
Partial semantic typing and agreement suffice. -/
theorem dispatch_overlap (em : I.M.Equivariant)
    (typed : TypLab (.prod M U) h B)
    (folded : AgreeLab (.slet (.pair .stoup .stoup) h) .stoup B)
    (hp : p ∈ B.at γ x) (hq : q ∈ B.at γ x) (jp : Join p f w) (jq : Join q g w) :
    (p ∈ M.at γ x ∧ q ∈ M.at γ x) ∨ (p ∈ U.at γ x ∧ q ∈ U.at γ x) :=
  Proofs.dispatch_overlap em typed folded hp hq jp jq

section Standard

open SSA.Std

variable {Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {L : LTyR (model N) Δ l}
    {t u : RTm (model N) Δ l (.lab (.arr A))} {P Q : Assn (model N) (A :: Δ)}

theorem basis_antichain (R : Assn (model N) Δ) : Antichain (basis R) :=
  Proofs.basis_antichain R

/-- No bound on footprint size or finiteness of the assertion is needed. -/
theorem basis_covers (R : Assn (model N) Δ) : R.Entails ((basis R).star .top) :=
  Proofs.basis_covers R

/-- Exact for the same clients, argument and exits. One proof on the
remaining minimal heaps suffices. No weakening premise is needed. -/
theorem meet_core_iff (d : EqAt L t u P) (e : EqAt L t u Q) :
    EqAt L t u (P.or Q) ↔ EqAt L t u (core P Q) :=
  Proofs.meet_core_iff d e

/-- Every component of the residual union still witnesses both obstructions. -/
theorem core_reduced (P Q : Assn (model N) (A :: Δ)) :
    Reduced ((core P Q).and P) (diff (core P Q) P) :=
  Proofs.core_reduced P Q

/-- The test stops after one pass. No further footprint is removed. -/
theorem core_eq (r : Reduced P Q) : core P Q = P.or Q :=
  Proofs.core_eq r

/-- The original binary meet test over all records is equivalent, at
the same context, to testing disjoint antichains at one arrow. -/
theorem meet_failure_iff : RecordSaturation.MeetFailure N Δ ↔ ReducedFailure N Δ :=
  Proofs.meet_failure_iff

/-- Equivalently, the existential rule with a binary witness. -/
theorem bit_failure_iff : RecordSaturation.ExFailure N Δ RecordObstruction.Bit ↔ ReducedFailure N Δ :=
  RecordSaturation.ex_failure_iff.trans (RecordSaturation.meet_failure_iff.symm.trans meet_failure_iff)

/-- A failed test necessarily has an admitted environment, argument and heap. -/
theorem active_of_failure (d : EqAt L t u P) (f : ¬ EqAt L t u (P.or Q)) :
    ∃ δ, ((P.or Q).sat δ).Nonempty :=
  Proofs.active_of_failure d f

variable {δ : (model N).env (A :: Δ)} {b : RTm (model N) Δ (.prod (.arr A) (.arr A)) (.lab (.arr A))}
    {φ ψ θ : Fx}

/-- No identity-preserving branch selection on a nonempty reduced test.
Even the two individually saturated output domains are too small. -/
theorem no_dispatch (r : Reduced P Q) (active : ((P.or Q).sat δ).Nonempty)
    (typed : TypLab (.prod (.arr A (P.star .top) φ) (.arr A (Q.star .top) ψ))
      b (.arr A (P.or Q) θ)) :
    ¬ AgreeLab (.slet (.pair .stoup .stoup) b) .stoup (.arr A (P.or Q) θ) :=
  Proofs.no_dispatch r active typed

/-- Excludes a retraction proved by any of the original rules,
with arbitrary modes and grades. No restriction on loops or ghosts. -/
theorem no_derived_dispatch (r : Reduced P Q) (active : ((P.or Q).sat δ).Nonempty) {m : Mode}
    (typed : Der (specs N) (HeapTypicality.effects N)
      (.lab m (.prod (.arr A (P.star .top) φ) (.arr A (Q.star .top) ψ)) b (.arr A (P.or Q) θ))) :
    ¬ EqAt (.arr A (P.or Q) .none) (.slet (.pair .stoup .stoup) b) .stoup (P.or Q) :=
  Proofs.no_derived_dispatch r active typed

end Standard

end SSA.RecordBasis
