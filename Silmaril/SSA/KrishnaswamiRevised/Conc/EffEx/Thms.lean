module

public import Silmaril.SSA.Krishnaswami.Conc.EffEx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EffEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffEx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {Es : EffSem I} {l k k' : S.LTy}
  {L : LTyR T.parts Γ l} {A : S.Ty}

theorem CEffLabRev.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CEffLabRev Es L t M) (h' : CEffLabRev Es L t M') : CEffLabRev Es L t (M.meet M') :=
  CEffLabRev.proof_meet h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CEffRegRev.ex {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffRegRev Es L.wk r.wk P δ) : CEffRegRev Es L r P.ex δ :=
  CEffRegRev.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CEffLabRev.ex {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLabRev Es L.wk t.wk M) : CEffLabRev Es L t M.ex :=
  CEffLabRev.proof_ex hE hW1 h

/-- The effect clause of `fix↓`. -/
theorem CEffLabRev.fixTotal {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLabRev Es L s K) (ht : CEffLabRev Es (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CEffLabRev Es L (.fix s t) M.ex :=
  CEffLabRev.proof_fixTotal hE hW1 ρ hρ hs ht

end Ref

end SSA
