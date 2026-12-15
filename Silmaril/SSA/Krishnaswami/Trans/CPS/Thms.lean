module

public import Silmaril.SSA.Krishnaswami.Trans.CPS.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Trans.CPS

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CPS.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy VEq CEq Side)

/-! ## Data is fixed by the self-translation -/

namespace EEC

/-- Contexts of data types are fixed: `(ofCtx Γ)ᵛ = ofCtx Γ`. -/
@[simp]
theorem dv_ofCtx : (Γ : SSA.Ctx S) → Ctx.dv (ofCtx Γ) = ofCtx Γ :=
  proof_dv_ofCtx

/-- The translation of the type of `E⟦a⟧` is the label type of the continuation:
`(F (ofTy A))ᶜ = ofTy A ⇒ R`. -/
theorem dc_F_ofTy (A : S.Ty) : (CTy.F (ofTy A)).dc = CTy.arr (ofTy A) .ans :=
  congrArg (CTy.arr · .ans) (dv_ofTy A)

/-- `p v` at propositionally equal types is `p v`, across an equation between the contexts. -/
theorem Val.popAt_heq {Γ Γ' : Ctx S} (p : S.POp) {A B : VTy S.Base} (hΓ : Γ = Γ')
    (hA : ofTy (S.psrc p) = A) (hB : ofTy (S.ptrg p) = B) {v : Val S Γ A}
    {v' : Val S Γ' (ofTy (S.psrc p))} (hv : HEq v v') :
    HEq (Val.popAt p hA hB v) (Val.pop p v') :=
  Val.proof_popAt_heq p hΓ hA hB hv

/-- `f(v; t)` at propositionally equal types is `f(v; t)`, across equations between the
contexts and the stoups. -/
theorem Cmp.oplAt_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} (f : S.EOp) {A B : VTy S.Base}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (hA : ofTy (S.esrc f) = A) (hB : ofTy (S.etrg f) = B)
    {v : Val S Γ A} {v' : Val S Γ' (ofTy (S.esrc f))} {t : Cmp S Γ Δ (.arr B .ans)}
    {t' : Cmp S Γ' Δ' (.arr (ofTy (S.etrg f)) .ans)} (hv : HEq v v') (ht : HEq t t') :
    HEq (Cmp.oplAt f hA hB v t) (Cmp.opl f v' t') :=
  Cmp.proof_oplAt_heq f hΓ hΔ hA hB hv ht

/-- `fix s (k. t)` at propositionally equal types is `fix s (k. t)`, across equations between
the contexts, the stoups and the label types. -/
theorem Cmp.fixAt_heq {Γ Γ' : Ctx S} {Δ Δ' : Stoup S} {L L' M M' : LTy S.Base}
    {P Q : CTy S.Base} (hΓ : Γ = Γ') (hΔ : Δ = Δ') (eL : L = L') (eM : M = M')
    (hL : L.toC = P) (hM : M.toC = Q) {s : Cmp S Γ Δ P} {s' : Cmp S Γ' Δ' L'.toC}
    {t : Cmp S Γ (some (.with_ P Q)) Q} {t' : Cmp S Γ' (some (.with_ L'.toC M'.toC)) M'.toC}
    (hs : HEq s s') (ht : HEq t t') :
    HEq (Cmp.fixAt hL hM s t) (Cmp.fix s' t') :=
  Cmp.proof_fixAt_heq hΓ hΔ eL eM hL hM hs ht

end EEC

/-- A variable of a context of data types is fixed: `xᵛ` is `x`. -/
theorem Var.emb_dv_heq : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) → HEq x.emb.dv x.emb :=
  @Var.proof_emb_dv_heq S

/-! ## Embedding composites of renamings -/

/-- The embedding of a composite of renamings. -/
theorem Ren.emb_comp_eq {Γ Δ Θ : Ctx S} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (ρ.comp ρ').emb = ρ.emb.comp ρ'.emb :=
  Ren.proof_emb_comp_eq ρ ρ'

/-- The embedding of the identity renaming. -/
theorem Ren.emb_id_eq (Γ : Ctx S) : (Ren.id Γ).emb = EEC.Ren.id (ofCtx Γ) := by
  funext B y; exact Ren.emb_id Γ y

namespace Tm

/-- `toVal_dv_heq`, with the effect as a hypothesis, so that the induction is on a term at any
effect. -/
theorem toValAux_dv_heq {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) (h : ε = .pure) :
    HEq (v.toValAux h).dv (v.toValAux h) :=
  proof_toValAux_dv_heq v h

/-- Data values are fixed by the self-translation: `(v.toVal)ᵛ` is `v.toVal`, as a
heterogeneous equality across `(ofCtx Γ)ᵛ = ofCtx Γ` and `(ofTy A)ᵛ = ofTy A`. -/
theorem toVal_dv_heq {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : HEq v.toVal.dv v.toVal :=
  toValAux_dv_heq v rfl

/-- Data values are fixed by the self-translation (proofs.md §7.7, "values of the fragment are
fixed by `(−)ᵛ`"): the transport of `(v.toVal)ᵛ` along `(ofCtx Γ)ᵛ = ofCtx Γ` and
`(ofTy A)ᵛ = ofTy A` is `v.toVal`. -/
theorem toVal_dv {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    v.toVal.dv.cast (EEC.dv_ofCtx Γ) (EEC.dv_ofTy A) = v.toVal :=
  (EEC.Val.cast_eq_iff_heq _ _ _ _).2 (toVal_dv_heq v)

/-- `(E⟦a⟧)ᶜ` is `Ec⟦a⟧`, as a heterogeneous equality across `(ofCtx Γ)ᵛ = ofCtx Γ` and
`(ofTy A)ᵛ = ofTy A`.  This is an identity of terms. -/
theorem E_dc_heq {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) : HEq a.E.dc a.Ec :=
  proof_E_dc_heq a

/-- `(E⟦a⟧)ᶜ`, transported along `(ofCtx Γ)ᵛ = ofCtx Γ` and `(F (ofTy A))ᶜ = ofTy A ⇒ R`, is
`Ec⟦a⟧`. -/
theorem E_dc_cast {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    a.E.dc.cast (EEC.dv_ofCtx Γ) (congrArg some (EEC.dc_F_ofTy A)) rfl = a.Ec :=
  (EEC.Cmp.cast_eq_iff_heq _ _ _ _ _).2 (E_dc_heq a)

/-! ## Theorem 7.7 -/

/-- proofs.md §7.7 without transports, for `Cren`:
`C⟦a[ρ]⟧(x. r) = Ec⟦a⟧[ρ][λx. r/k]` in EEC†, for every side condition.

Induction on `a`, for all `ρ` and `r`. -/
theorem Cren_toCmp (U : Side S) : ∀ {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy}
    (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L),
    CEq U (a.Cren ρ r).toCmp ((a.Ec.ren ρ.emb).ssubst (.lam r.toCmp)) :=
  @proof_Cren_toCmp S U

/-- proofs.md §7.7 without transports: `C⟦a⟧(x. r) = Ec⟦a⟧[λx. r/k]` in EEC†. -/
theorem C_toCmp (U : Side S) {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A)
    (r : Reg S (A :: Γ) L) : CEq U (a.C r).toCmp (a.Ec.ssubst (.lam r.toCmp)) := by
  have h := Cren_toCmp U a (Ren.id Γ) r
  rwa [Ren.emb_id_eq, EEC.Cmp.ren_id] at h

/-- The generalization of Theorem 7.7 to `Cren`, with its accumulated renaming:
`C⟦a[ρ]⟧(x. r) = (E⟦a⟧)ᶜ[ρ][λx. r/k]` in EEC†, for every side condition `U`.

`(E⟦a⟧)ᶜ` is transported along `(ofCtx Γ)ᵛ = ofCtx Γ` and `(F (ofTy A))ᶜ = ofTy A ⇒ R` (see the
module docstring). -/
theorem Cren_eq_E_dc (U : Side S) {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy}
    (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    CEq U (a.Cren ρ r).toCmp
      (((a.E.dc.cast (EEC.dv_ofCtx Γ) (congrArg some (EEC.dc_F_ofTy A)) rfl).ren ρ.emb).ssubst
        (.lam r.toCmp)) := by
  rw [E_dc_cast]
  exact Cren_toCmp U a ρ r

/-- **Theorem 7.7 of proofs.md (notes Theorem 4.2): `C` is the CPS translation of `E`.**
If `Γ ⊢ a : A` and `Γ, x : A | k : L ⊢ r : R` then, in EEC† with any side condition `U`,

`C⟦a⟧(x. r) = (E⟦a⟧)ᶜ[λx. r/k]`.

`(E⟦a⟧)ᶜ` is a computation over `(ofCtx Γ)ᵛ` with stoup `k : (F (ofTy A))ᶜ`; it is transported
along `(ofCtx Γ)ᵛ = ofCtx Γ` and `(F (ofTy A))ᶜ = ofTy A ⇒ R` (see the module docstring). -/
theorem C_eq_E_dc (U : Side S) {ε : Eff} {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S ε Γ A)
    (r : Reg S (A :: Γ) L) :
    CEq U (a.C r).toCmp
      ((a.E.dc.cast (EEC.dv_ofCtx Γ) (congrArg some (EEC.dc_F_ofTy A)) rfl).ssubst
        (.lam r.toCmp)) := by
  rw [E_dc_cast]
  exact C_toCmp U a r

end Tm

end SSA
