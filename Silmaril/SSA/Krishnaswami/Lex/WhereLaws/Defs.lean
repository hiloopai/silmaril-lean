module

public import Silmaril.SSA.Krishnaswami.Lex.WhereEqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/WhereLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of where-blocks (ssa.md §2.6)

* `Rgn.wh_let`, `Rgn.wh_letpair`, `Rgn.wh_case`, `Rgn.wh_nil`: (Dist).
* `LEqv.whFix_perm`, `Rgn.wh_perm`: (Perm).
* `Rgn.wh_dead`: a where-block that the body does not jump into can be removed.
* `Rgn.wh_fuse_a`, `Rgn.wh_fuse_b`: (Fuse).
* `LEqv.whFix_dc1`, `Rgn.wh_dc1`: (DC1).

"`r` does not jump to `N`" is stated as: `r` is `q.lren (Ren.appR N)` for a region `q` typed
without `N`.  (Fuse) and (DC1) are derived here from (BW) and `wh_dead`, as in
ssa.md; the second proof of (DC1) there, from (Pres) and (Dead), is not formalized.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

/-- The labels of `N ++ L` mapped to those of `N' ++ L`, by `π` on `N`. -/
def Ren.appMap {N N' : Ctx S} (L : Ctx S) (π : Ren N N') : Ren (N ++ L) (N' ++ L) :=
  fun A x => Var.appCases N (motive := fun _ => Var (N' ++ L) A) (fun y => (π y).appL)
    (fun z => Var.appR N' z) x

theorem Ren.appMap_appL {N N' : Ctx S} (L : Ctx S) (π : Ren N N') {A : S.Ty} (x : Var N A) :
    Ren.appMap L π x.appL = (π x).appL :=
  Var.appCases_appL _ _ x

theorem Ren.appMap_appR {N N' : Ctx S} (L : Ctx S) (π : Ren N N') {A : S.Ty} (x : Var L A) :
    Ren.appMap L π (Var.appR N x) = Var.appR N' x :=
  Var.appCases_appR N _ _ x

namespace Rgn

variable {Γ : Ctx S} {L N N' N₁ N₂ : Ctx S}

/-- The blocks `(W₁, W₂)`, in the label context `(N₂ ++ N₁) ++ L`. -/
def catBlocks (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) :
    Blocks S Γ L (N₂ ++ N₁) :=
  fun A z => Var.appCases N₂ (motive := fun _ => Rgn S (A :: Γ) ((N₂ ++ N₁) ++ L))
    (fun y => (W₂ y).lren (Ren.assocInv N₂)) (fun x => (W₁ x).lren (Ren.assocInv N₂)) z

end Rgn

end SSA
