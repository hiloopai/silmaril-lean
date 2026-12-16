module

public import Silmaril.SSA.SSAReorder.Lexical.Defs
import Silmaril.Proofs.SSA.SSAReorder.Lexical.Substitution
import Silmaril.Proofs.SSA.SSAReorder.Lexical.Dead

/-! New proofs for Neel Krishnaswami’s lexical rules, §§2.3 and 2.6. -/

public section

namespace SSA.Rgn

open LTm

variable {S : Sig} {Γ K K' L M N : Ctx S}

/-- Forwarding substitutions act as renamings even under recursive where-blocks. -/
theorem lsubst_ofRen (r : Rgn S Γ K) (ρ : Ren K K') :
    r.lsubst (LSubst.ofRen ρ) = r.lren ρ :=
  Proofs.lsubst_ofRen r ρ

/-- Eta for each forwarded branch identifies the substitution record with restriction. -/
theorem tr_ofRen (ρ : Ren K K') :
    LEqv (LSubst.ofRen (Γ := Γ) ρ).tr (rstr ρ .stoup) :=
  Proofs.tr_ofRen ρ

/-- (E2c) as a specialization of (E2b). -/
theorem tr_lren_of_lsubst (r : Rgn S Γ K) (ρ : Ren K K') :
    LEqv (r.lren ρ).tr (r.tr.ssubst (rstr ρ .stoup)) :=
  Proofs.tr_lren_of_lsubst r ρ

/-- (Fuse b′) Only the distinguished block encloses the group N.
The types of r, W and U enforce the non-jump and parameter freshness conditions. -/
theorem wh_fuse_b' {B : S.Ty} (r : Rgn S Γ ((B :: M) ++ L))
    (s : Rgn S (B :: Γ) (N ++ ((B :: M) ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var M A → Rgn S (A :: Γ) ((B :: M) ++ L))
    (U : Blocks S Γ ((B :: M) ++ L) N) :
    Eqv (wh (B :: M) r (consBlocks (wh N s fun _ y => (U y).ren Ren.wk.lift) W))
      (wh (N ++ (B :: M)) ((r.lren (Ren.appR N)).lren (Ren.assocInv N))
        (catBlocks (consBlocks s fun _ x => (W x).lren (Ren.appR N)) U)) :=
  Proofs.wh_fuse_b' r s W U

end SSA.Rgn

namespace SSA.LEqv

open LTm

variable {S : Sig} {Γ K M N : Ctx S}

/-- (Pres) presents the joint fix by a pair. (Dead) determines the first
component. There is no hypothesis at all on the second group's blocks. -/
theorem whFix_split_dead
    (v : ∀ ⦃A : S.Ty⦄, Var M A → Reg S (A :: Γ) (lty (M ++ K)))
    (w : ∀ ⦃A : S.Ty⦄, Var (N ++ M) A → Reg S (A :: Γ) (lty ((N ++ M) ++ K)))
    (hv : ∀ ⦃A : S.Ty⦄ (x : Var M A),
      LEqv (w (Var.appR N x))
        (((v x).ssubst (rstr (Ren.appR N) .stoup)).ssubst (rstr (Ren.assocInv N) .stoup))) :
    ∃ d : Lbl S Γ (lty K) (lty N), LEqv (whFix (N ++ M) w) (cat N (whFix M v) d) :=
  Proofs.whFix_split_dead v w hv

/-- (DC1) Restriction to the retained blocks by (Pres) and (Dead). -/
theorem whFix_dc1_of_dead
    (v : ∀ ⦃A : S.Ty⦄, Var M A → Reg S (A :: Γ) (lty (M ++ K)))
    (w : ∀ ⦃A : S.Ty⦄, Var (N ++ M) A → Reg S (A :: Γ) (lty ((N ++ M) ++ K)))
    (hv : ∀ ⦃A : S.Ty⦄ (x : Var M A),
      LEqv (w (Var.appR N x))
        (((v x).ssubst (rstr (Ren.appR N) .stoup)).ssubst (rstr (Ren.assocInv N) .stoup))) :
    LEqv (rstr (Ren.appR N) (whFix (N ++ M) w)) (whFix M v) :=
  Proofs.whFix_dc1_of_dead v w hv

end SSA.LEqv

namespace SSA.Rgn

open LTm

variable {S : Sig} {Γ L M N : Ctx S}

/-- (DC1) Drop the unused group N without solving its recursive subsystem. -/
theorem wh_dc1_of_dead (r : Rgn S Γ (M ++ L)) (W : Blocks S Γ L M)
    (U : Blocks S Γ (M ++ L) N) :
    Eqv (wh (N ++ M) ((r.lren (Ren.appR N)).lren (Ren.assocInv N))
        (catBlocks (fun _ x => (W x).lren (Ren.appR N)) U))
      (wh M r W) :=
  Proofs.wh_dc1_of_dead r W U

end SSA.Rgn
