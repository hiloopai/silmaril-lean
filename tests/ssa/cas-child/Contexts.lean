module

import Silmaril.SSA.CASChild.Thms

namespace SSA
open RAV CASChoice CASContinuation CASChoiceTyping CASTypedContext
open Designated.Ref (CAx CAssn)
open scoped ProdAlg

-- Any legal placement, with any common input, including the empty resource.
example {σ : (standard ℕ).sig.Ty} {C : Context (standard ℕ) (.arr (.base .val)) (.arr σ)}
    {Ax : CAx (standard ℕ).threads} {F G : CAssn (standard ℕ).threads []}
    {Q : CAssn (standard ℕ).threads [σ]} {φ ψ : Fx} {V : RA.View ℕ} {m : Mem ℕ}
    (ctx : At (standard ℕ) Ax F φ C Q ψ G) (init : Initial (standard ℕ) G V m) :
    projected _ (C.plug number) V m = projected _ (C.plug pick) V m :=
  (projected_iff _ ctx (number_der Ax F φ) (pick_der Ax F φ) init).mp
    (CASChild.number_context ctx init).observed

-- A concrete fork with the Boolean choice in its child. The parent joins.
-- The initial view and framed history memory are arbitrary.
example (V : RA.View ℕ) (m : Mem ℕ) :
    let P := tested ℕ
    let C := joined P (.sum .unit .unit)
    let c := start P C flipCas V
    let d := start P C (primitive P) V
    InChild P _ C ∧ observed c m = observed d m ∧
      (RPoolDiverges (machine ℕ) c m ↔ RPoolDiverges (machine ℕ) d m) ∧
      (RPoolDeadlocks9BA (machine ℕ) c m ↔ RPoolDeadlocks9BA (machine ℕ) d m) := by
  intro P C c d
  let Ax : CAx P.threads := fun _ _ _ _ => False
  have h := joined_der P Ax (.sum .unit .unit) (Designated.Ref.obsA P.threads [] ⊤ ∅)
  have cmp := CASChild.flipCas_context h (Initial.main P V m)
  exact ⟨.fork, cmp.observed, cmp.diverges, cmp.deadlocks⟩

-- A typed publication separates full histories even though the projections agree.
example :
    let P := tested ℕ
    let C := publish ℕ
    let c := start P C flipCas RA.View.zero
    let d := start P C (primitive P) RA.View.zero
    observed c SepAlg.emp = observed d SepAlg.emp ∧
      outR (machine ℕ) c SepAlg.emp ≠ outR (machine ℕ) d SepAlg.emp := by
  intro P C c d
  let Ax : CAx P.threads := fun _ _ _ _ => False
  have h := publish_der Ax (Designated.Ref.obsA P.threads [] ⊤ ∅)
  exact ⟨(CASChild.flipCas_context h (Initial.main P _ _)).observed, publish_ne⟩

end SSA
