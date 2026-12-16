module

public import Silmaril.SSA.BasePreservation.Observation.Defs
import Silmaril.Proofs.SSA.BasePreservation.Observation.Replacement

/-! S2 with the original heap contract of Neel Krishnaswami’s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. These are new proofs. -/

public section

namespace SSA.BasePreservation.Observation

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} (v : Tm sig .pure Γ data)

/-- At a given fresh name, both the result and the returned heap are fixed. -/
theorem post_iff (γ : (model N).env Γ) (a : N) (x : (model N).ty result) (w : Heap N) :
    w ∈ (post v).sat ((γ, a), x) ↔ x = (a, (model N).val v γ) ∧ w = Heap.single a ((model N).val v γ) :=
  Proofs.post_iff v γ a x w

/-- Both components escape. Freshness is relative to the entire ambient context. -/
theorem sample_total :
    Der (specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr result (freshExit (post v)) .one) (sample v) .emp Fx.detNb) :=
  Proofs.sample_total v

/-- Substitution acts on the input of allocation and respects the observation binder. -/
theorem sample_subst (σ : Subst Γ Δ) :
    (sample (N := N) v).subst σ = sample (v.subst σ) :=
  Proofs.sample_subst v σ

/-- The exit relation transports across the name and result binders. -/
theorem post_subst (σ : Subst Γ Δ) :
    (post (N := N) v).substS σ.lift.lift = post (v.subst σ) :=
  Proofs.post_subst v σ

/-- The returned heap and value meet both uniqueness premises of replacement. -/
theorem unique_post : NoChoice (post (N := N) v) :=
  Proofs.unique_post v

/-- For any continuation and frame with transportable endpoint typings, reapply
replacement in the target context. No restriction on the support of its values. -/
theorem last_subst (σ : Subst Γ Δ) {l : sig.LTy} {L : LTyR (model N) Γ l}
    {F : Assn (model N) Γ} {r : RTm (model N) (result :: Γ) l .reg} {ε ε' : Fx}
    (hl : WithProducers (.reg .part L (.slet (.lam r) (sample v)) (Assn.emp.star F) ε))
    (hr : WithProducers (.reg .part L (statement .emp (post v) r) (Assn.emp.star F) ε')) :
    Step (specs N) (HeapTypicality.effects N) (Der (specs N) (HeapTypicality.effects N)) .replace
      (subst (heapSubst N)
        (.eqReg L (.slet (.lam r) (sample v)) (statement .emp (post v) r) (Assn.emp.star F)) σ) :=
  Proofs.last_subst v σ hl hr

/-- Derive the equation with a forwarding continuation. -/
theorem replacement :
    Der (specs N) (HeapTypicality.effects N) (equation v) :=
  Proofs.replacement v

/-- Retype the producer and rederive the equation after any value substitution. -/
theorem replacement_subst (σ : Subst Γ Δ) :
    Der (specs N) (HeapTypicality.effects N) (subst (heapSubst N) (equation v) σ) :=
  Proofs.replacement_subst v σ

/-- In particular the variable added by weakening may carry names. -/
theorem replacement_wk (A : sig.Ty) :
    Der (specs N) (HeapTypicality.effects N) (wk A (equation v)) :=
  Proofs.replacement_wk v A

/-- The observation is outside the heap-code fragment. -/
theorem not_heapCode : ¬ HeapCode (sample (N := N) v) := fun h => h

end SSA.BasePreservation.Observation
