module

public import Silmaril.SSA.Krishnaswami9BA.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLabSubst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.Sig.ToLabEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ToLabEqv.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The erased equality is the equality of λ_lab, read through the translation (bridge.md 2.3, (B3b))

* `EEqv.toLab`: if each axiom is an equation of λ_lab between the translations, then two erased
  terms that are equal in `EEqv Ax` have translations that are equal in `LEqv`, over the signature
  with the thread operations.  A rule of λ_lab goes to itself; the congruence of a thread former
  goes to the congruences of `let x = f(v); −`, of `case` and of the stoup let.
* `EEqv.toLab_noAx`: the case of no axiom.
-/

@[expose] public section

namespace SSA

variable {S : Sig} {tid lck : S.Base}

local notation "S⁺" => Sig.withThr S tid lck

/-- **(B3b)**: the erased equality, read through the translation, is the equality of λ_lab. -/
theorem EEqv.toLab
    {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
    (hAx : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      LEqv e.toLab e'.toLab)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {e e' : ETm S tid lck Γ L P} (h : EEqv Ax e e') :
    LEqv e.toLab e'.toLab :=
  EEqv.proof_toLab hAx h

/-- The erased equality with no axiom is the equality of λ_lab, read through the translation. -/
theorem EEqv.toLab_noAx {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {e e' : ETm S tid lck Γ L P}
    (h : EEqv (fun _ _ => False) e e') : LEqv e.toLab e'.toLab :=
  EEqv.toLab (fun h => h.elim) h

end SSA
