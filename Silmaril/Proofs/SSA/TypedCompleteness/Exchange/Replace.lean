module

public import Silmaril.Proofs.SSA.TypedCompleteness.Exchange.Beta

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Exchange.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {B : sig.Ty} {t : R N (B :: Γ) A}

@[expose] noncomputable def generate (Q : Assn (model N) (B :: X :: Γ))
    (t : R N (B :: Γ) A) : R N Γ A :=
  .new (.inhale B Q (t.ren Ren.wk.lift))

theorem genAcross (Q : Assn (model N) (B :: X :: Γ)) (h : Across t) : Across (generate Q t) :=
  fun _ => newTy (inhaleTy _ (across_ren h Ren.wk.lift _))

@[expose] noncomputable def hidden (Q : Assn (model N) (B :: X :: Γ)) : Assn (model N) (B :: Γ) :=
  ((Q.ren Ren.swap).and Assn.fresh₂).ex

-- Use the original one-name rule with an empty owned footprint and
-- arbitrary preserved heap. The result is passed to an actual continuation.
theorem replace {c : R N Γ B} {Q : Assn (model N) (B :: X :: Γ)}
    (d : Der (specs N) (effects N) (.reg .tot (.arr B (hidden Q) .one) c .emp Fx.detNb))
    (hc : Ty c) (hq : NoChoice Q) (ht : Across t) :
    Eql (.slet (.lam t) c) (.exhale .unit .emp (generate Q t).wk) := by
  have l : Ty (.slet (.lam t) c) := .sletReg (lamTy (here ht)) hc
  have r := exhaleTy (genAcross Q ht (Ren.wk (A := .unit)))
  have eq : (generate Q t).wk (A := .unit) =
      .new (.inhale B (Q.ren Ren.wk.lift.lift) ((t.ren Ren.wk.lift).ren Ren.wk.lift)) := by
    simp only [generate, RTm.wk, RTm.ren, Chains.Proofs.ren_comp, ← Ren.lift_comp, Ren.wk_comp_lift]
  change Ty (.exhale .unit .emp (generate Q t).wk) at r
  rw [eq] at r ⊢
  have ee := emp_star (Assn.top (I := model N) (Γ := Γ))
  have h := Der.replace (Q := Q) (F := .top) t d trivial (fun _ => Set.subsingleton_singleton)
    hq (fun y => ⟨y, rfl⟩) (l.conseq (fun _ _ _ => trivial)) (r.conseq (fun _ _ _ => trivial))
  rwa [ee] at h

end SSA.TypedCompleteness.Exchange.Proofs
