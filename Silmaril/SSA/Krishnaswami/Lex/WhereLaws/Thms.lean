module

public import Silmaril.SSA.Krishnaswami.Lex.WhereLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lex.WhereLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/WhereLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace LEqv

variable {Γ : Ctx S} {K N N' N₁ N₂ : Ctx S} {L₀ : S.LTy}

theorem rstr_appMap_cat (π : Ren N N') (a : Lbl S Γ L₀ (lty K)) (b : Lbl S Γ L₀ (lty N')) :
    LEqv (rstr (Ren.appMap K π) (cat N' a b)) (cat N a (rstr π b)) :=
  proof_rstr_appMap_cat π a b

/-- Restricting along `π` and then along a section of `π` is the identity. -/
theorem rstr_rstr_cancel (π : Ren N' N) (π' : Ren N N')
    (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x) (b : Lbl S Γ L₀ (lty N)) :
    LEqv (rstr π' (rstr π b)) b :=
  proof_rstr_rstr_cancel π π' hπ b

/-- (Perm), ssa.md §2.6, for the record of blocks: `F_W' = (F_W)|_N'`.  The blocks of `W'` are
those of `W` along a map of labels `π : N' → N` that has a section `π'`; a reordering is an
instance. -/
theorem whFix_perm (w : ∀ ⦃A : S.Ty⦄, Var N A → Reg S (A :: Γ) (lty (N ++ K)))
    (w' : ∀ ⦃A : S.Ty⦄, Var N' A → Reg S (A :: Γ) (lty (N' ++ K)))
    (π : Ren N' N) (π' : Ren N N') (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x)
    (hw : ∀ ⦃A : S.Ty⦄ (x : Var N' A),
      LEqv (w' x) ((w (π x)).ssubst (rstr (Ren.appMap K π') .stoup))) :
    LEqv (whFix N' w') (rstr π (whFix N w)) :=
  proof_whFix_perm w w' π π' hπ hw

/-- (DC1), ssa.md §2.6, for the record of blocks: `(F_W)|_N₁ = F_W₁` when the blocks of `W₁`
do not jump to `N₂`. -/
theorem whFix_dc1
    (w₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Reg S (A :: Γ) (lty (N₁ ++ K)))
    (w₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Reg S (A :: Γ) (lty (N₂ ++ (N₁ ++ K))))
    (w : ∀ ⦃A : S.Ty⦄, Var (N₂ ++ N₁) A → Reg S (A :: Γ) (lty ((N₂ ++ N₁) ++ K)))
    (hw₂ : ∀ ⦃A : S.Ty⦄ (y : Var N₂ A),
      LEqv (w y.appL) ((w₂ y).ssubst (rstr (Ren.assocInv N₂) .stoup)))
    (hw₁ : ∀ ⦃A : S.Ty⦄ (x : Var N₁ A),
      LEqv (w (Var.appR N₂ x))
        (((w₁ x).ssubst (rstr (Ren.appR N₂) .stoup)).ssubst (rstr (Ren.assocInv N₂) .stoup))) :
    LEqv (rstr (Ren.appR N₂) (whFix (N₂ ++ N₁) w)) (whFix N₁ w₁) :=
  proof_whFix_dc1 w₁ w₂ w hw₂ hw₁

end LEqv

namespace Rgn

variable {Γ : Ctx S} {L N N' N₁ N₂ : Ctx S}

/-! ## (Dist) -/

/-- (Dist): `(let x = a; r) where W ≈ let x = a; (r where W)`. -/
theorem wh_let {ε : Eff} {A : S.Ty} (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) (N ++ L))
    (W : Blocks S Γ L N) :
    Eqv (wh N (let_ a r) W) (let_ a (wh N r fun _ x => (W x).ren Ren.wk.lift)) :=
  proof_wh_let a r W

/-- (Dist): `(let (x, y) = e; r) where W ≈ let (x, y) = e; (r where W)`. -/
theorem wh_letpair {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.prod A B))
    (r : Rgn S (B :: A :: Γ) (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N (letpair e r) W)
      (letpair e (wh N r fun _ x => (W x).ren (Ren.wk.comp Ren.wk).lift)) :=
  proof_wh_letpair e r W

/-- (Dist): `(case e {ιl x : r, ιr y : s}) where W ≈ case e {ιl x : r where W, ιr y : s where W}`. -/
theorem wh_case {ε : Eff} {A B : S.Ty} (e : Tm S ε Γ (.sum A B)) (r : Rgn S (A :: Γ) (N ++ L))
    (s : Rgn S (B :: Γ) (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N (case e r s) W)
      (case e (wh N r fun _ x => (W x).ren Ren.wk.lift)
        (wh N s fun _ x => (W x).ren Ren.wk.lift)) :=
  proof_wh_case e r s W

/-- (Dist): `r where () ≈ r`. -/
theorem wh_nil (r : Rgn S Γ L) (W : Blocks S Γ L []) : Eqv (wh [] r W) r :=
  (tr_wh [] r W).trans (.of_eq (LTm.ssubst_stoup _))

/-! ## (Perm) -/

/-- (Perm), ssa.md §2.6: `r where W' ≈ r where W`, when `W'` is `W` along a map of labels
`π : N' → N` with a section `π'`. -/
theorem wh_perm (π : Ren N' N) (π' : Ren N N') (hπ : ∀ ⦃A : S.Ty⦄ (x : Var N A), π (π' x) = x)
    (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) :
    Eqv (wh N' (r.lren (Ren.appMap L π')) fun _ x => (W (π x)).lren (Ren.appMap L π'))
      (wh N r W) :=
  proof_wh_perm π π' hπ r W

/-! ## Dead blocks and nested where-blocks -/

/-- (DC1) with `W₁` empty: `r where W ≈ r` when `r` does not jump to the labels of `W`. -/
theorem wh_dead (q : Rgn S Γ L) (W : Blocks S Γ L N) :
    Eqv (wh N (q.lren (Ren.appR N)) W) q := by
  refine (tr_wh _ _ _).trans (((tr_lren q _).ssubst_left _).trans ?_)
  rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  exact (LEqv.ssubst_right _ (LEqv.rstr_appR_cat _ _)).trans (.of_eq (LTm.ssubst_stoup _))

/-- (BW) again, with `catBlocks`. -/
theorem wh_bekic' (r : Rgn S Γ (N₂ ++ (N₁ ++ L)))
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv (wh (N₂ ++ N₁) (r.lren (Ren.assocInv N₂)) (catBlocks W₁ W₂))
      (wh N₁ (wh N₂ r W₂) fun _ x => wh N₂ (W₁ x) fun _ y => (W₂ y).ren Ren.wk.lift) :=
  wh_bekic r W₁ W₂

/-- (Fuse)(a), ssa.md §2.6 (cfg-fuse₁ of [SSA]): `(r where W₂) where W₁ ≈ r where (W₁, W₂)` if
the blocks of `W₁` do not jump to `N₂`. -/
theorem wh_fuse_a (r : Rgn S Γ (N₂ ++ (N₁ ++ L))) (W₁ : Blocks S Γ L N₁)
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv (wh N₁ (wh N₂ r W₂) W₁)
      (wh (N₂ ++ N₁) (r.lren (Ren.assocInv N₂))
        (catBlocks (fun _ x => (W₁ x).lren (Ren.appR N₂)) W₂)) :=
  ((wh_bekic' r (fun _ x => (W₁ x).lren (Ren.appR N₂)) W₂).trans
    (Eqv.wh_congr (Eqv.refl _) fun _ x => wh_dead (W₁ x) _)).symm

/-- (Fuse)(b), ssa.md §2.6 (cfg-fuse₂ of [SSA]), with every block of the first group under
a copy of `W₂`: `r where (ℓᵢ(xᵢ) : {tᵢ where W₂},)ᵢ ≈ r where (W₁, W₂)` if `r` does not jump to
`N₂`.  For a block `tᵢ` that does not jump to `N₂`, `tᵢ where W₂ ≈ tᵢ` by `wh_dead`. -/
theorem wh_fuse_b (r : Rgn S Γ (N₁ ++ L))
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv (wh N₁ r fun _ x => wh N₂ (W₁ x) fun _ y => (W₂ y).ren Ren.wk.lift)
      (wh (N₂ ++ N₁) ((r.lren (Ren.appR N₂)).lren (Ren.assocInv N₂)) (catBlocks W₁ W₂)) :=
  ((wh_bekic' (r.lren (Ren.appR N₂)) W₁ W₂).trans
    (Eqv.wh_congr (wh_dead r W₂) fun _ _ => Eqv.refl _)).symm

/-- (DC1), ssa.md §2.6: `r where (W₁, W₂) ≈ r where W₁` if `r` and the blocks of `W₁` do not
jump to `N₂`.  The blocks of `W₂` may jump anywhere. -/
theorem wh_dc1 (r : Rgn S Γ (N₁ ++ L)) (W₁ : Blocks S Γ L N₁)
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Eqv (wh (N₂ ++ N₁) ((r.lren (Ren.appR N₂)).lren (Ren.assocInv N₂))
        (catBlocks (fun _ x => (W₁ x).lren (Ren.appR N₂)) W₂))
      (wh N₁ r W₁) :=
  (wh_fuse_a (r.lren (Ren.appR N₂)) W₁ W₂).symm.trans
    (Eqv.wh_congr (wh_dead r W₂) fun _ _ => Eqv.refl _)

end Rgn

end SSA
