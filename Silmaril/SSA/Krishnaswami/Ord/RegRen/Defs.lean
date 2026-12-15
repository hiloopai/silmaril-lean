module

public import Silmaril.SSA.Krishnaswami.Ord.Reg.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Renaming the region of a block (for ssa.md §4.3)

`Rgn.ren` and `Rgn.lren` compose and commute.  `extLift Δ ρ` is the renaming `ρ` under the
telescope `Δ`.  `lvl B ρ C κ W` is one level of `reg(D)`: the block `B`, renamed along `ρ` and `κ`,
with the blocks `W` declared around its terminator.  Renaming a level gives a level (`lvl_ren`,
`lvl_lren`); `lvl_perm` is (Perm) and `lvl_hoist` is (H2) for levels.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

/-- Re-bracketing of label contexts: `(N₂ ++ N₁) ++ K` to `N₂ ++ (N₁ ++ K)`. -/
def Ren.assoc {K N₁ : Ctx S} (N₂ : Ctx S) : Ren ((N₂ ++ N₁) ++ K) (N₂ ++ (N₁ ++ K)) :=
  fun A x => Var.appCases (N₂ ++ N₁) (motive := fun _ => Var (N₂ ++ (N₁ ++ K)) A)
    (fun y => Var.appCases N₂ (motive := fun _ => Var (N₂ ++ (N₁ ++ K)) A)
      (fun y₂ => y₂.appL) (fun y₁ => Var.appR N₂ y₁.appL) y)
    (fun k => Var.appR N₂ (Var.appR N₁ k)) x

namespace Ord

/-! ## Renaming under a telescope -/

/-- The renaming `ρ` under the telescope `Δ`. -/
def extLift : (Δ : Ctx S) → {Γ Γ' : Ctx S} → Ren Γ Γ' → Ren (ext Γ Δ) (ext Γ' Δ)
  | [], _, _, ρ => ρ
  | _ :: Δ, _, _, ρ => extLift Δ ρ.lift

/-- The weakening from `Γ` to `Γ, x : B, Δ`. -/
def wkExt {Γ : Ctx S} (B : S.Ty) (Δ : Ctx S) : Ren Γ (ext (B :: Γ) Δ) :=
  fun _ x => Var.extL (.s x)

/-! ## One level of `reg(D)` -/

variable {Γ' Γ Δ J K : Ctx S}

/-- One level of `reg(D)`: `e; (τ where W)`, for the block `B = e; τ` renamed along `ρ` and `κ`, and
blocks `W` for the labels `C`. -/
def lvl (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) (C : Ctx S) (κ : Ren J (C ++ K))
    (W : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K)) : Rgn S Γ K :=
  (B.ren κ ρ).lets.plug (.wh C (B.ren κ ρ).tmr.rgn W)

end Ord

end SSA
