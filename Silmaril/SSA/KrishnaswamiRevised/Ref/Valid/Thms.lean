module

public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Ref.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Valid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyR I Γ l}

/-- sub: a stronger assertion at a label, and an effect with fewer predicates.  At an exit whose
assertion has no state nothing is asked. -/
theorem ValidLab.subRev {M M' : LTyR I Γ k} {t : RTm I Γ l (.lab k)} (h : ValidLab m L t M)
    (hM : M.SubRev M') : ValidLab m L t M' :=
  ValidLab.proof_subRev h hM

/-! ### Rules that use the requirements on the model -/

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hI hW1 in
theorem ValidReg.narrowRev {L' : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
    (h : ValidReg m L r P ε) (hL : L'.SubRev L) : ValidReg m L' r P ε :=
  ValidReg.proof_narrowRev hE h hL

omit hI hW1 in
theorem ValidLab.narrowRev {L' : LTyR I Γ l} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)}
    (h : ValidLab m L t M) (hL : L'.SubRev L) : ValidLab m L' t M :=
  ValidLab.proof_narrowRev hE h hL

end Rules

end Ref

end SSA
