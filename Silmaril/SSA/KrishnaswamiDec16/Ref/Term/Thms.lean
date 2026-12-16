module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Term.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Term.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace RTmD16

variable {I : ModelD16 𝔸 S W}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTmD16 I Γ l P) →
    (γ : I.env Γ) → SemRel I π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S W _ I π

end RTmD16

end Ref

end SSA
