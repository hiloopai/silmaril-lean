module

public import Silmaril.SSA.PowersetComparison.Pure.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Pure

/-! New proofs connecting Neel Krishnaswami's two models on the pure
fragment. Both feedback operators use least solutions. -/

public section

namespace Silmaril.SSA.PowersetComparison.Pure

open _root_.SSA AssertionPowerset AssertionCompleteness

variable {H X Y Z V A : Type} {R : A → Type} {k : X → Y} {l : Z → V}

variable {c : X → Beh H (Z ⊕ X)} {d : Y → Tree R (V ⊕ Y)}

/-- Comparison of the least loops for a possibly non-injective data map. -/
theorem iteration (h : ∀ x, Match (Sum.map l k) (c x) (d (k x))) (x : X) :
    Match l (dagger c x) (Tree.dagger d (k x)) :=
  Proofs.iteration h x

variable {N W : Type} [SepAlg H] [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {C : Spec H S} {I : Ref.Model N S W} {f : DataMap C I} {Γ : Ctx S}

theorem value (h : Preserves f) {Γ : Ctx S} {B : S.Ty} (v : Tm S .pure Γ B) (γ : C.Env Γ) :
    val f B (C.interp.interpP v γ) = I.val v (env f Γ γ) :=
  Proofs.value h v γ

/-- A relation on actual λ_lab terms, including nested loops and records of exits. -/
theorem compare (h : Preserves f) {L : S.LTy} {P : S.CTy}
    (t : LTm S Γ L P) (ht : fragment True (fun _ => False) t) (γ : C.Env Γ) (x : C.Arg P) :
    Match (exit f L) (C.run t γ x) (applyTree f P ((realize I t).den (env f Γ γ)) x) :=
  Proofs.compare h t ht γ x

end Silmaril.SSA.PowersetComparison.Pure
