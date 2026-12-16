module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.Erase.Defs
import Silmaril.Proofs.SSA.KrishnaswamiInterpErasure.Conc.Erase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace CTm

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

/-- The erasure of a substitution for the stoup. -/
theorem erased_ssubst (t : CTm T Γ ξ l P) (θ : CTm T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).erased = t.erased.ssubst θ.erased :=
  proof_erased_ssubst t θ

/-- **The partial erasure of (S1) is the erasure**, where the erasure is a term of λ_lab. -/
theorem erase_eq_erased_toL (t : CTm T Γ ξ l P) : t.erase = t.erased.toL := by
  induction t with
  | observe A Q r ih => exact ih
  | _ => simp_all [CTm.erase, CTm.erased, ETm.toL]

/-- Where the partial erasure is defined, the erasure is its result. -/
theorem erased_of_erase {t : CTm T Γ ξ l P} {u : LTm S ξ.ctx l P} (h : t.erase = some u) :
    t.erased = u.toDesignated 𝒩 :=
  ETm.toL_eq_some ((erase_eq_erased_toL t).symm.trans h)

/-- The erasure of an embedded term of λ_lab is the term, over the variables of `Comp.all9BA Γ`. -/
theorem erased_emb (u : LTm S Γ l P) :
    (LTm.emb T u).erased = (u.ren (Comp.allIn Γ)).toDesignated 𝒩 :=
  erased_of_erase (CTm.erase_emb u)

/-- **The two sides of the rule `ghost-assn-observe` have the same erasure**: the assertion of an
`observe` is not seen. -/
theorem erased_ghostAssnObserve {A : S.Ty} (Q Q' : Assn I (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg) : (CTm.observe A Q r).erased = (CTm.observe A Q' r).erased := rfl

/-- **The two sides of the law `observe` have the same erasure**: `let ‖y‖ = observe(y. P); r`
and `r[e/y]`. -/
theorem erased_observe_gsubst₁ {A : S.Ty} (Q : Assn I (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) : (CTm.observe A Q r).erased = (r.gsubst₁ e).erased :=
  (erased_gsubst₁ r e).symm

/-- **The two sides of the law `observe-discard` have the same erasure.** -/
theorem erased_observe_wkG {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) :
    (CTm.observe A Q r.wkG).erased = r.erased :=
  erased_wkG r

end CTm

end Ref

end SSA.Designated
