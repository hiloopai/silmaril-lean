module

import Silmaril.SSA.CASChoiceTyping.Thms
import Silmaril.SSA.CASContinuation.Thms

namespace SSA
open CASChoice CASChoiceTyping Designated.RAV.Atomic RAV.Atomic RAV SepAlg
open scoped ProdAlg

-- The original instance, no region axioms, an obligation at a child's level.
example (φ : Fx) :
    let T := iThr ℕ
    let F := Designated.Ref.obsA T [] 0 ∅
    ∀ r ∈ [number, pick], RunOrder.Ref.CDerOn (aSpecs T Counting.iapp Counting.iapp_smul)
      (aEff T) (fun _ _ _ _ => False) (fun _ => Ref.CRuleD16.NoRoInv)
      (.reg .part (.arr (.base Std.SBase.val) F.wk φ) r F Fx.none) := by
  intro T F r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact number_der _ F φ
  · obtain rfl := List.mem_singleton.mp hr
    exact pick_der _ F φ

-- Both endpoint derivations and the separating context at the very same hole.
example :
    let P := tested ℕ
    let Ax : Designated.Ref.CAx P.threads := fun _ _ _ _ => False
    let F := Designated.Ref.obsA P.threads [] ⊤ ∅
    Typed P Ax F Fx.none flipCas ∧ Typed P Ax F Fx.none (primitive P) ∧
    RunOrder.Ref.CCtxDer (specs P) (effects P) Ax (fun _ => Ref.CRuleD16.NoRoInv)
      (.arr (.sum .unit .unit) F.wk Fx.none) F
      (.reg (.arr (.sum .unit .unit) (kept F).wk Fx.one) (publish ℕ) F) ∧
    outR (machine ℕ) (plugged flipCas, Views.init RA.View.zero) emp ≠
      outR (machine ℕ) (plugged (primitive P), Views.init RA.View.zero) emp ∧
    CASContinuation.observed (plugged flipCas, Views.init RA.View.zero) emp =
      CASContinuation.observed (plugged (primitive P), Views.init RA.View.zero) emp :=
  ⟨flipCas_der _ _ _, primitive_der _ _ _ _, publish_der _ _, publish_ne,
    (CASContinuation.publish_same _ _).observed⟩

end SSA
