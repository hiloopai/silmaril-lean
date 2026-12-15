module

public import Silmaril.SSA.Krishnaswami.Trans.CLemmas.Thms
public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Thms
public import Silmaril.SSA.Krishnaswami.EEC.DualInvol.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CPS.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `C` is the CPS translation of `E` (proofs.md §7.7, notes Theorem 4.2)

For `Γ ⊢ a : A` in λ_iter and a region `Γ, x : A | k : L ⊢ r : R` of λ_lab, in the theory of EEC†

```
C⟦a⟧(x. r)  =  (E⟦a⟧)ᶜ[λx. r/k].
```

* `Tm.C_eq_E_dc` is this statement, for every side condition `U` of the uniformity rules: the
  proof uses neither of them.
* `Tm.Cren_eq_E_dc` is the generalization that the induction needs.  `C` is `Tm.Cren` with the
  identity renaming, and the recursion of `Cren` accumulates a renaming `ρ`, so the statement is
  `C⟦a[ρ]⟧(x. r) = (E⟦a⟧)ᶜ[ρ][λx. r/k]`.
* `Tm.toVal_dv` (and `Tm.toVal_dv_heq`): values of the fragment are fixed by `(−)ᵛ`.

## The formulation with transports

`a.E` has type `Cmp S (ofCtx Γ) none (F (ofTy A))`, so its translation `a.E.dc` is a computation
over the context `(ofCtx Γ)ᵛ`, with stoup `k : (F (ofTy A))ᶜ` and of type `R`.  By definition
`(F (ofTy A))ᶜ` is `(ofTy A)ᵛ ⇒ R`.  The region `λx. r` is `Cmp.lam r.toCmp`, a computation over
`ofCtx Γ` of type `ofTy A ⇒ R`.  The equations

```
EEC.dv_ofCtx Γ : (ofCtx Γ)ᵛ = ofCtx Γ          EEC.dv_ofTy A : (ofTy A)ᵛ = ofTy A
```

hold by induction on `Γ` and on `A`, not by definition.  So the right side of the theorem is

```
(a.E.dc.cast (dv_ofCtx Γ) (congrArg some (dc_F_ofTy A)) rfl).ssubst (.lam r.toCmp)
```

where `Cmp.cast` (`SSA/EEC/Dual.lean`) transports a computation along equations between
contexts, stoups and types, and `EEC.dc_F_ofTy A : (F (ofTy A))ᶜ = ofTy A ⇒ R`.  The type `R` is
not transported.  The left side is `(a.C r).toCmp`, the image in EEC† of a region of λ_lab.  The
statement for values is `v.toVal.dv.cast (dv_ofCtx Γ) (dv_ofTy A) = v.toVal`, an identity of
terms.

## The proof

The proof does not work with transports.  `Tm.Ec a` is `(E⟦a⟧)ᶜ` written out by the derived
clauses of proofs.md §7.1, `(F v)ᶜ ≡ k(vᵛ)` and `(let F x = t; u)ᶜ ≡ tᶜ[λx. uᶜ/k]`, with the data
types and data values left unchanged: a computation over `ofCtx Γ` with stoup `k : ofTy A ⇒ R`,
defined by recursion on `a`.  Then

* `Tm.E_dc_heq : HEq a.E.dc a.Ec`, and `Tm.E_dc_cast` with the transport.  This is an identity
  of terms.  It is proved by induction on `a`: the two sides are built by the same term formers
  from heterogeneously equal subterms, over indices that are equal by `dv_ofCtx` and `dv_ofTy`
  (the three formers with a transport of their own, `popAt`, `oplAt` and `fixAt`, by
  `Val.popAt_heq`, `Cmp.oplAt_heq`, `Cmp.fixAt_heq`);
* `Tm.Cren_toCmp : CEq U (a.Cren ρ r).toCmp ((a.Ec.ren ρ.emb).ssubst (.lam r.toCmp))`, by
  induction on `a` for all `ρ` and `r`, with the case analysis of proofs.md §7.7.

In the case analysis, each clause of `C` is the clause of `Ec` after ⇒-β and let-β:
`(λy. r)(p x) = let y = p x; r`.  Two cases use ⇒-η.  For `case`, proofs.md quotes 6.1(c), an
equation of λ_lab; here its two steps are done in EEC†: the join point `let k = λz. r; …` of the
clause of `C` is substituted by the stoup let rule, and the continuation `z. k(z)` of the two
branches is `k`.  For `iter`, the clause of `C` applies `Loop(b; y. r)` to the variable `x₀` that
the continuation binds, and `λx₀. Loop(b; y. r)(x₀) = Loop(b; y. r)`.  The fixed point of
`(E⟦iter a {ιr x : b}⟧)ᶜ` and `Loop(b; y. r)` are the same term once the induction hypothesis
for `b` is used under the `fix`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy VEq CEq Side)

namespace Tm

/-! ## The CPS translation, without transports -/

/-- `Ec⟦a⟧`: the CPS translation of `a`, a region of the label fragment of EEC† in stoup
`k : A ⇒ R`.  It is `(E⟦a⟧)ᶜ` computed by the derived clauses of proofs.md §7.1,
`(F v)ᶜ ≡ k(vᵛ)` and `(let F x = t; u)ᶜ ≡ tᶜ[λx. uᶜ/k]`, with the data values and data types left
unchanged, so that it lives over `ofCtx Γ` and `ofTy A`:

```
Ec⟦x⟧ ≡ k(x)                         Ec⟦p a⟧ ≡ Ec⟦a⟧[λx. k(p x)/k]
Ec⟦f a⟧ ≡ Ec⟦a⟧[λx. f(x; k)/k]        Ec⟦let x = a; b⟧ ≡ Ec⟦a⟧[λx. Ec⟦b⟧/k]
Ec⟦iter a {ιr x : b}⟧ ≡ Ec⟦a⟧[fix k (k'. λx. Ec⟦b⟧[λw. d(w, k')/k])/k]
    where d(w, k') ≡ case w {ιl y. (fst k')(y); ιr x'. (snd k')(x')}
```

`Tm.E_dc_heq` and `Tm.E_dc_cast` say that it is `(E⟦a⟧)ᶜ`. -/
def Ec : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A →
    EEC.Cmp S (ofCtx Γ) (some (.arr (ofTy A) .ans)) .ans
  | _, _, _, .var x => .app .stoup (.var x.emb)
  | _, _, _, .pop p a => a.Ec.ssubst (.lam (.app .stoup (.pop p (.var .z))))
  | _, _, _, .eop f a => a.Ec.ssubst (.lam (.opl f (.var .z) .stoup))
  | _, _, _, .let_ a b => a.Ec.ssubst (.lam b.Ec)
  | _, _, _, .unit => .app .stoup .unit
  | _, _, _, .pair a b =>
      a.Ec.ssubst (.lam (b.Ec.wk.ssubst (.lam (.app .stoup (.pair (.var (.s .z)) (.var .z))))))
  | _, _, _, .letpair a c =>
      a.Ec.ssubst (.lam (.letpair (.var .z) (c.Ec.ren EEC.Ren.wk.lift.lift)))
  | _, _, _, .inl a => a.Ec.ssubst (.lam (.app .stoup (.inl (.var .z))))
  | _, _, _, .inr a => a.Ec.ssubst (.lam (.app .stoup (.inr (.var .z))))
  | _, _, _, .case a b c => a.Ec.ssubst (.lam (.case (.var .z) b.Ec.wk₁ c.Ec.wk₁))
  | _, _, _, .abort a => a.Ec.ssubst (.lam (.abort (.var .z)))
  | _, _, _, .iter (A := A) (B := B) a b =>
      a.Ec.ssubst (.fix (L := .arr (ofTy B)) (M := .arr (ofTy A)) .stoup
        (.lam (b.Ec.ssubst (.lam (.case (.var .z) (.app (.fst .stoup) (.var .z))
          (.app (.snd .stoup) (.var .z)))))))

end Tm

end SSA
