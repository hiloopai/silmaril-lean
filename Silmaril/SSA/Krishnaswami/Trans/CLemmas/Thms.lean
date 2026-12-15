module

public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Trans.CLemmas

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The translation `C` and its continuation (proofs.md §6.1)

* `Tm.Cren_congr` (6.1(a)): `C⟦a⟧(x. r)` respects equality of the continuation `r`.
* `Tm.Cren_ssubst` (6.1(b)): substitution for the stoup goes into the continuation, as an
  identity of terms.
* `Tm.Cren_case` (6.1(c)): the join point in the `case` clause of `C` can be expanded.

`C` is `Tm.Cren` with the identity renaming; the statements are for `Cren`, whose recursion
carries a renaming.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm

namespace Tm

/-- proofs.md 6.1(b): `(C⟦a⟧(x. r))[θ/k] ≡ C⟦a⟧(x. r[θ/k])`. -/
theorem Cren_ssubst : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → {L L₀ : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) → (θ : Lbl S Δ L₀ L) →
    (a.Cren ρ r).ssubst θ = a.Cren ρ (r.ssubst θ.wk) :=
  @proof_Cren_ssubst S

/-- proofs.md 6.1(a): if `r = r'` then `C⟦a⟧(x. r) = C⟦a⟧(x. r')`. -/
theorem Cren_congr : {ε : Eff} → {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} →
    (a : Tm S ε Γ A) → (ρ : Ren Γ Δ) → {r r' : Reg S (A :: Δ) L} → LEqv r r' →
    LEqv (a.Cren ρ r) (a.Cren ρ r') :=
  @proof_Cren_congr S

/-- proofs.md 6.1(c): the join point of the `case` clause can be expanded,
`C⟦case a {ιl x : b, ιr y : c}⟧(z. r) = C⟦a⟧(w. case w {ιl x. C⟦b⟧(z. r); ιr y. C⟦c⟧(z. r)})`. -/
theorem Cren_case {ε : Eff} {Γ Δ : Ctx S} {A B C : S.Ty} {L : S.LTy} (a : Tm S ε Γ (.sum A B))
    (b : Tm S ε (A :: Γ) C) (c : Tm S ε (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case a b c).Cren ρ r)
      (a.Cren ρ (.case (.var .z) (b.Cren (ρ.comp Ren.wk).lift r.wk₁.wk₁)
        (c.Cren (ρ.comp Ren.wk).lift r.wk₁.wk₁))) :=
  proof_Cren_case a b c ρ r

end Tm

end SSA
