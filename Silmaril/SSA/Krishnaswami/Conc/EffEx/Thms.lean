module

public import Silmaril.SSA.Krishnaswami.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ren.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeForget.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesTotal.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EffEx

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffEx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rules `∃`, `meet` and `fix↓` for the effect clause (notes/concurrent/proofs-laws.md, L3 (b))

* `supports_postE`: the postcondition of the effect clause is supported by the names of the
  environment.
* `CEffReg.ex`, `CEffLab.ex`: the rule `∃`.  The premise is `π`-safe at each witness, knowing the
  names of the witness.  They are forgotten (`PiSafe.forget_names`).
* `CEffLab.meet`.
* `CEffLab.fixTotal`: the effect clause of `fix↓`.  It does not use the order: the body, checked
  assuming `M` at a smaller variant, is checked assuming `M` at some variant, and the rule is `fix`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {Es : EffSem I} {l k k' : S.LTy}
  {L : LTyR T.parts Γ l} {A : S.Ty}

/-- The postcondition of the effect clause is supported by the names of the environment. -/
theorem supports_postE (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postE L γ o π) :=
  proof_supports_postE L γ o π

theorem CEffLab.meet {M M' : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CEffLab Es L t M) (h' : CEffLab Es L t M') : CEffLab Es L t (M.meet M') :=
  CEffLab.proof_meet h h'

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- The rule `∃` for a region. -/
theorem CEffReg.ex {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} {δ : Fx}
    (h : CEffReg Es L.wk r.wk P δ) : CEffReg Es L r P.ex δ :=
  CEffReg.proof_ex hE hW1 h

/-- The rule `∃` for a label term. -/
theorem CEffLab.ex {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CEffLab Es L.wk t.wk M) : CEffLab Es L t M.ex :=
  CEffLab.proof_ex hE hW1 h

/-- The effect clause of `fix↓`. -/
theorem CEffLab.fixTotal {O : S.Ty} {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hs : CEffLab Es L s K) (ht : CEffLab Es (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CEffLab Es L (.fix s t) M.ex :=
  CEffLab.proof_fixTotal hE hW1 ρ hρ hs ht

end Ref

end SSA
