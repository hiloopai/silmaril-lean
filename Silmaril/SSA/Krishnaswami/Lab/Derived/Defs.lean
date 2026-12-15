module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Derived.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: closure properties of the equational theory (proofs.md §0.4, §2.2(a))

The "standard facts" of proofs.md §0.4 for λ_lab, and the derived rule 2.2(a).

* `VEqv.ren`, `LEqv.ren`: the theories are closed under renaming (hence weakening).
* `VEqv.subst`, `LEqv.subst`: the theories are closed under simultaneous substitution of values.
* `LEqv.ssubst_left`: `u = u'` implies `u[t/k] = u'[t/k]`.
* `LEqv.ssubst_right`: `t = t'` implies `u[t/k] = u[t'/k]` (2.2(a), second statement).
* `VEqv.subst_congr`, `LEqv.subst_congr`: substitutions that are pointwise provably equal
  (`VSubstEqv`) give provably equal results; `VEqv.subst₁_congr` and `LEqv.subst₁_congr` are the
  case of a single substitution (2.2(a), first statement).

The closure properties are proved by induction on derivations.  2.2(a) for value substitution is
proved by induction on the term, which is the congruence argument of proofs.md applied to all of
`e`; the second statement of 2.2(a) is proved from the rule for the stoup let, as in proofs.md.

`VEqv` and `LEqv` are equivalence relations (`VEqv.equivalence`, `LEqv.equivalence`), with `Trans`
instances so that `calc` works, and `LTm S Γ L P` is a `Setoid` under `LEqv`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-! ## Equivalence relations -/

namespace VEqv

variable {Γ Δ : Ctx S} {A B : S.Ty}

/-- Identical values are equal. -/
theorem of_eq {v v' : Tm S .pure Γ A} (h : v = v') : VEqv v v' := h ▸ .refl v

theorem equivalence : Equivalence (VEqv (S := S) (Γ := Γ) (A := A)) :=
  ⟨VEqv.refl, VEqv.symm, VEqv.trans⟩

instance : Trans (VEqv (S := S) (Γ := Γ) (A := A)) VEqv VEqv := ⟨VEqv.trans⟩

end VEqv

namespace LEqv

variable {Γ Δ : Ctx S} {L L₀ : S.LTy} {P : S.CTy} {A B : S.Ty}

/-- Identical terms are equal. -/
theorem of_eq {u u' : LTm S Γ L P} (h : u = u') : LEqv u u' := h ▸ .refl u

theorem equivalence : Equivalence (LEqv (S := S) (Γ := Γ) (L := L) (P := P)) :=
  ⟨LEqv.refl, LEqv.symm, LEqv.trans⟩

instance : Trans (LEqv (S := S) (Γ := Γ) (L := L) (P := P)) LEqv LEqv := ⟨LEqv.trans⟩

/-- Label terms and regions up to provable equality. -/
instance setoid (S : Sig) (Γ : Ctx S) (L : S.LTy) (P : S.CTy) : Setoid (LTm S Γ L P) :=
  ⟨LEqv, equivalence⟩

end LEqv

/-! ## Provably equal substitutions -/

/-- Two substitutions are provably equal when they are so at each variable. -/
def VSubstEqv {Γ Δ : Ctx S} (σ σ' : Subst Γ Δ) : Prop :=
  ∀ ⦃A : S.Ty⦄ (x : Var Γ A), VEqv (σ x) (σ' x)

end SSA
