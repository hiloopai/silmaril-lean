module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Erase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Erase.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace ETm

variable {S : Sig} {tid lck : S.Base} {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy}

/-- An erased term that is a term of λ_lab is that term. -/
theorem toL_eq_some {e : ETm S tid lck Γ L P} {u : LTm S Γ L P} (h : e.toL = some u) :
    e = u.toE tid lck :=
  proof_toL_eq_some h

end ETm

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

variable {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l l₀ : S.LTy} {P : S.CTy}

/-- Ghost code is erased: the erasure of `observe` is that of its body. -/
theorem er_observe {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg) :
    (CTm9BA.observe A Q r).er = r.er := rfl

/-- The erasure of a renaming is the renaming of the erasure on the computational variables. -/
theorem er_ren (t : CTm9BA T Γ ξ l P) (ρ : MRen ξ ζ) : (t.ren ρ).er = t.er.ren ρ.val :=
  proof_er_ren t ρ

/-- **The erasure of a substitution** is the substitution of the erasure by the values for the
computational variables: the logical terms for the ghost variables are not seen. -/
theorem er_subst (t : CTm9BA T Γ ξ l P) (σ : MSubst ξ ζ) : (t.subst σ).er = t.er.subst σ.val := by
  induction t generalizing Δ with
  | observe A Q r ih => exact ih σ.liftG
  | _ => simp_all [CTm9BA.subst, CTm9BA.er, ETm.subst]

theorem er_wk {A : S.Ty} (t : CTm9BA T Γ ξ l P) : (t.wk (A := A)).er = t.er.wk :=
  proof_er_wk t

/-- **A ghost variable that is added is not seen.** -/
theorem er_wkG {A : S.Ty} (t : CTm9BA T Γ ξ l P) : (t.wkG (A := A)).er = t.er :=
  proof_er_wkG t

/-- `⌊r[v/x]⌋ = ⌊r⌋[v/x]`, for a computational variable. -/
theorem er_subst₁ {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l P) (v : Tm S .pure ξ.ctx A) :
    (r.subst₁ v).er = r.er.subst₁ v := by
  rw [CTm9BA.subst₁, er_subst]
  rfl

/-- **A logical term for a ghost variable is not seen**: `⌊r[e/y]⌋ = ⌊r⌋` for `y` a ghost
variable. -/
theorem er_gsubst₁ {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.g l P) (e : Tm S .pure Γ A) :
    (r.gsubst₁ e).er = r.er := by
  rw [CTm9BA.gsubst₁, er_subst, MSubst.consG_val, MSubst.id_val, ETm.subst_id]

/-- The erasure of a substitution for the stoup. -/
theorem er_ssubst (t : CTm9BA T Γ ξ l P) (θ : CTm9BA T Γ ξ l₀ (.lab l)) :
    (t.ssubst θ).er = t.er.ssubst θ.er :=
  proof_er_ssubst t θ

/-- **The partial erasure of (S1) is the erasure**, where the erasure is a term of λ_lab. -/
theorem erase_eq_toL (t : CTm9BA T Γ ξ l P) : t.erase = t.er.toL := by
  induction t with
  | observe A Q r ih => exact ih
  | _ => simp_all [CTm9BA.erase, CTm9BA.er, ETm.toL]

/-- Where the partial erasure is defined, the erasure is its result. -/
theorem er_of_erase {t : CTm9BA T Γ ξ l P} {u : LTm S ξ.ctx l P} (h : t.erase = some u) :
    t.er = u.toE T.tid T.lck :=
  ETm.toL_eq_some ((erase_eq_toL t).symm.trans h)

/-- The erasure of an embedded term of λ_lab is the term, over the variables of `Comp.all Γ`. -/
theorem er_emb (u : LTm S Γ l P) :
    (u.emb9BA T).er = (u.ren (Comp.allIn Γ)).toE T.tid T.lck :=
  er_of_erase (CTm9BA.erase_emb u)

/-- **The two sides of the rule `ghost-assn-observe` have the same erasure**: the assertion of an
`observe` is not seen. -/
theorem er_ghostAssnObserve {A : S.Ty} (Q Q' : AssnD16 I (A :: Γ))
    (r : CTm9BA T (A :: Γ) ξ.g l .reg) : (CTm9BA.observe A Q r).er = (CTm9BA.observe A Q' r).er := rfl

/-- **The two sides of the law `observe` have the same erasure**: `let ‖y‖ = observe(y. P); r`
and `r[e/y]`. -/
theorem er_observe_gsubst₁ {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (e : Tm S .pure Γ A) : (CTm9BA.observe A Q r).er = (r.gsubst₁ e).er :=
  (er_gsubst₁ r e).symm

/-- **The two sides of the law `observe-discard` have the same erasure.** -/
theorem er_observe_wkG {A : S.Ty} (Q : AssnD16 I (A :: Γ)) (r : CTm9BA T Γ ξ l .reg) :
    (CTm9BA.observe A Q r.wkG).er = r.er :=
  er_wkG r

end CTm9BA

end Ref

end SSA
