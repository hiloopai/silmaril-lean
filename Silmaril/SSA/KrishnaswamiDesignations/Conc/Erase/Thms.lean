module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Erase.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Erase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Erase.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

namespace CTm

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

/-- The erasure of a substitution for the stoup. -/
theorem er_ssubst (t : CTm T Γ ξ l P) (θ : CTm T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).er = t.er.ssubst θ.er :=
  proof_er_ssubst t θ

/-- **The partial erasure of (S1) is the erasure**, where the erasure is a term of λ_lab. -/
theorem erase_eq_toL (t : CTm T Γ ξ l P) : t.erase = t.er.toL := by
  induction t with
  | observe A Q r ih => exact ih
  | _ => simp_all [CTm.erase, CTm.er, ETm.toL]

/-- Where the partial erasure is defined, the erasure is its result. -/
theorem er_of_erase {t : CTm T Γ ξ l P} {u : LTm S ξ.ctx l P} (h : t.erase = some u) :
    t.er = u.toDesignated 𝒩 :=
  ETm.toL_eq_some ((erase_eq_toL t).symm.trans h)

/-- The erasure of an embedded term of λ_lab is the term, over the variables of `Comp.all Γ`. -/
theorem er_emb (u : LTm S Γ l P) :
    (LTm.emb T u).er = (u.ren (Comp.allIn Γ)).toDesignated 𝒩 :=
  er_of_erase (CTm.erase_emb u)

/-- **The two sides of the rule `ghost-assn-observe` have the same erasure**: the assertion of an
`observe` is not seen. -/
theorem er_ghostAssnObserve {A : S.Ty} (Q Q' : Assn I.toInterpretation (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg) : (CTm.observe A Q r).er = (CTm.observe A Q' r).er := rfl

/-- **The two sides of the law `observe` have the same erasure**: `let ‖y‖ = observe(y. P); r`
and `r[e/y]`. -/
theorem er_observe_gsubst₁ {A : S.Ty} (Q : Assn I.toInterpretation (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) : (CTm.observe A Q r).er = (r.gsubst₁ e).er :=
  (er_gsubst₁ r e).symm

/-- **The two sides of the law `observe-discard` have the same erasure.** -/
theorem er_observe_wkG {A : S.Ty} (Q : Assn I.toInterpretation (A :: Γ)) (r : CTm T Γ ξ l .reg) :
    (CTm.observe A Q r.wkG).er = r.er :=
  er_wkG r

end CTm

end Ref

end SSA.Designated
