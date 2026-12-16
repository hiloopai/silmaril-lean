module

import Silmaril.SSA.KrishnaswamiSyntax.Ref.Thms

/-! Use Neel Krishnaswami's substitution and equivariance laws without choosing a machine. -/

namespace SSA.Interpreted.Ref

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

example (I : Interpretation 𝔸 S W) (π : FinPerm 𝔸) {Γ Δ : Ctx S} {A : S.Ty}
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) (δ : I.env Δ) :
    I.val (v.subst σ) (π • δ) = π • I.val v (I.substEnv σ δ) := by
  rw [I.val_smul, I.val_subst]

example (M : SSA.Ref.Structured.Model 𝔸 S W) : M.flat.interpreted.flat.structured = M := by
  rw [SSA.Ref.ModelD16.flat_interpreted, SSA.Ref.Structured.Model.structured_flat]

end SSA.Interpreted.Ref
