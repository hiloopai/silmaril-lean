module

public import Silmaril.SSA.DataImplementation.Ghosts.Defs

import Silmaril.Proofs.SSA.DataImplementation.Ghosts

/-! Ghost outcome sets and private names under a change of sorts. -/

public section

namespace SSA.Ref.DataImplementation

open Nom Machine ImplementationMaps

variable {𝔸 X Y W : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] [NomSepAlg 𝔸 W]
  (e : X ≃ Y) (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x) (P : Fam 𝔸 Y W)

theorem family_support : supp (𝔸 := 𝔸) (family e he P) = supp P :=
  Proofs.family_support e he P

theorem inhale_image (w : W) :
    inhaleSet P w = onExit e he '' inhaleSet (family e he P) w :=
  Proofs.inhale_image e he P w

theorem exhale_image (w : W) :
    exhaleSet P w = onExit e he '' exhaleSet (family e he P) w :=
  Proofs.exhale_image e he P w

theorem observe_image (w : W) :
    observeSet P w = onExit e he '' observeSet (family e he P) w :=
  Proofs.observe_image e he P w

variable {S T : Sig} {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)

theorem ghost_preserves (hm : J.M.Equivariant) (k : GKind S.Ty) (p : GKind.Arg 𝔸 I.ty W k) :
    Preserves J.M I.M (Tree.op (⟨.inr k, p⟩ : I.sig.Act)) (V.ghostCode k p) :=
  Proofs.ghost_preserves V hm k p

theorem ghost_smul (k : GKind S.Ty) (p : GKind.Arg 𝔸 I.ty W k) (π : FinPerm 𝔸) :
    V.ghostCode k (π • p) = π • V.ghostCode k p :=
  Proofs.ghost_smul V k p π

end SSA.Ref.DataImplementation
