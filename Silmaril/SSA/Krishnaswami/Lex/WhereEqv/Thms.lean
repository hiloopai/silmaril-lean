module

public import Silmaril.SSA.Krishnaswami.Lex.Bekic.Thms
public import Silmaril.SSA.Krishnaswami.Lex.Eqv.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Lex.WhereEqv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/WhereEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Where-blocks in lexical SSA (ssa.md §2.4, §2.6)

* `Rgn.Eqv.let_congr`, …, `Rgn.Eqv.wh_congr`: `≈` is a congruence in the subregions.
* `Rgn.wh_bekic` (BW): `r where (W₁, W₂) ≈ (r where W₂) where (ℓᵢ(xᵢ) : {tᵢ where W₂},)ᵢ`.

A where-block `(W₁, W₂)` declares the labels `N₂ ++ N₁`.  Its body and blocks are given in the
label context `N₂ ++ (N₁ ++ L)` of the nested form and renamed along `Ren.assocInv`.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

theorem Var.appCases_appL {L : Ctx S} {A : S.Ty} : {N : Ctx S} →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var N A) →
    Var.appCases N l r x.appL = l x :=
  @Var.proof_appCases_appL S L A

theorem Var.appCases_appR {L : Ctx S} {A : S.Ty} : (N : Ctx S) →
    {motive : Var (N ++ L) A → Sort _} → (l : ∀ x : Var N A, motive x.appL) →
    (r : ∀ x : Var L A, motive (Var.appR N x)) → (x : Var L A) →
    Var.appCases N l r (Var.appR N x) = r x :=
  Var.proof_appCases_appR

namespace Rgn

variable {Γ : Ctx S} {L N N₁ N₂ : Ctx S}

/-- The translation of a where-block, after β for the stoup let:
`⟦r where W⟧ = ⟦r⟧[k ⋆ F_W / k']`. -/
theorem tr_wh (N : Ctx S) (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    LEqv (wh N r W).tr (r.tr.ssubst (cat N .stoup (whFix N fun _ x => (W x).tr))) :=
  proof_tr_wh N r W

namespace Eqv

theorem let_congr {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A) {r r' : Rgn S (A :: Γ) L}
    (h : Eqv r r') : Eqv (let_ a r) (let_ a r') :=
  Cren_congr a _ h

theorem letpair_congr {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.prod A B))
    {r r' : Rgn S (B :: A :: Γ) L} (h : Eqv r r') : Eqv (letpair e r) (letpair e r') :=
  Cren_congr e _ (.letpair_congr (.refl _) (LEqv.ren h _))

theorem case_congr {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.sum A B))
    {r r' : Rgn S (A :: Γ) L} {s s' : Rgn S (B :: Γ) L} (hr : Eqv r r') (hs : Eqv s s') :
    Eqv (case e r s) (case e r' s') :=
  Cren_congr e _ (.case_congr (.refl _) (LEqv.ren hr _) (LEqv.ren hs _))

theorem wh_congr {r r' : Rgn S Γ (N ++ L)} {W W' : Blocks S Γ L N} (hr : Eqv r r')
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var N A), Eqv (W x) (W' x)) : Eqv (wh N r W) (wh N r' W') :=
  .slet_congr (LEqv.cat_congr N (.refl _) (LEqv.whFix_congr hW)) hr

end Eqv

/-- (BW), ssa.md §2.6: `r where (W₁, W₂) ≈ (r where W₂) where (ℓᵢ(xᵢ) : {tᵢ where W₂},)ᵢ`,
with no condition on who jumps where. -/
theorem wh_bekic (r : Rgn S Γ (N₂ ++ (N₁ ++ L)))
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv
      (wh (N₂ ++ N₁) (r.lren (Ren.assocInv N₂)) fun A z =>
        Var.appCases N₂ (motive := fun _ => Rgn S (A :: Γ) ((N₂ ++ N₁) ++ L))
          (fun y => (W₂ y).lren (Ren.assocInv N₂)) (fun x => (W₁ x).lren (Ren.assocInv N₂)) z)
      (wh N₁ (wh N₂ r W₂) fun _ x => wh N₂ (W₁ x) fun _ y => (W₂ y).ren Ren.wk.lift) :=
  proof_wh_bekic r W₁ W₂

end Rgn

end SSA
