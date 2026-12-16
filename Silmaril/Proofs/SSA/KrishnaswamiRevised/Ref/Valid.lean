module

public import Silmaril.SSA.Krishnaswami.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Valid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyR I Γ l}

theorem ValidLab.proof_subRev {M M' : LTyR I Γ k} {t : RTm I Γ l (.lab k)} (h : ValidLab m L t M)
    (hM : M.SubRev M') : ValidLab m L t M' := fun γ e => by
  by_cases hne : (M'.at γ e).Nonempty
  · exact ((h γ e).mono (hM.1 γ e)).sub (hM.2 γ e hne)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact holdsL_empty _ _ _ _

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

omit hI hW1 in
theorem ValidReg.proof_narrowRev {L' : LTyR I Γ l} {P : Assn I Γ} {r : RTm I Γ l .reg}
    (h : ValidReg m L r P ε) (hL : L'.SubRev L) : ValidReg m L' r P ε := fun γ =>
  (h γ).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

omit hI hW1 in
theorem ValidLab.proof_narrowRev {L' : LTyR I Γ l} {M : LTyR I Γ k} {t : RTm I Γ l (.lab k)}
    (h : ValidLab m L t M) (hL : L'.SubRev L) : ValidLab m L' t M := fun γ e =>
  (h γ e).conseq_on (Machine.withGhost_equivariant hE)
    (L.supports_post γ) (L'.supports_post γ) L.fx_inv L'.fx_inv (le_refl _)
    (fun q hq => hL.1 γ q.1 hq) fun q hq => hL.2 γ q.1 ⟨q.2, hq⟩

end Rules

end Ref

end SSA
