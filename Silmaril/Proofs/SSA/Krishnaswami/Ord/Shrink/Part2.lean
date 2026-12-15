module

public import Silmaril.SSA.Krishnaswami.Ord.Shrink.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Shrink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {use' : P.Node → Ctx S} {ι : ∀ n, Ren (use' n) (P.use n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.proof_reg_shrinkTo (G : Prog P) (G' : Prog (P.shrink use' ι))
    (hG : ∀ n, (G'.blk n).ren (Ren.id _) (Ren.appLift (ent n) (ι n)) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), νΓ' x = νΓ x) : (d.shrinkTo νΓ' h).reg G' = d.reg G := by
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
    have hβ : (G'.blk (n.map Subtype.val)).ren κ
          (Ren.appLift (ent (n.map Subtype.val)) ((ι (n.map Subtype.val)).comp ρ)) =
        (G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ) := by
      rw [← hG (n.map Subtype.val), Blk.ren_comp, Ren.appLift_comp]
      rfl
    have hW : (fun (A : S.Ty) (c : Var C A) =>
          ((sub c).shrinkTo (use' := use') (ι := ι)
            ((P.shrink use' ι).scopeName (n.map Subtype.val) νΓ') (scopeName_shrink _ h)).reg G') =
        fun (A : S.Ty) (c : Var C A) => (sub c).reg G := by
      funext A c
      exact ih c _ _
    show ((G'.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ((ι (n.map Subtype.val)).comp ρ))).lets.plug
        (.wh C ((G'.blk (n.map Subtype.val)).ren κ
          (Ren.appLift _ ((ι (n.map Subtype.val)).comp ρ))).tmr.rgn
          fun A c => ((sub c).shrinkTo (use' := use') (ι := ι)
            ((P.shrink use' ι).scopeName (n.map Subtype.val) νΓ') (scopeName_shrink _ h)).reg G') =
      ((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).lets.plug
        (.wh C ((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).tmr.rgn
          fun A c => (sub c).reg G)
    rw [hβ, hW]

end Iface

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

theorem proof_fv_exact (n : P.Node) ⦃A : S.Ty⦄ (c : Var (G.fvCtx n) A) :
    (G.fv.blk n).FV (Var.appR (ent n) c) := by
  have h : (G.blk n).FV (Var.appR (ent n) (G.fvRen n c)) := (G.fvRen_range n _).1 ⟨c, rfl⟩
  rw [← G.fv_blk n] at h
  obtain ⟨x, hx, e⟩ := Blk.FV_of_ren _ _ _ _ h
  rcases Var.app_cases (ent n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [Ren.appLift_appL] at e
    rcases n with _ | ⟨B, ℓ⟩
    · cases y
    · cases y with
      | z => cases e
      | s y => cases y
  · rw [Ren.appLift_appR] at e
    obtain rfl : y = c := G.fvRen_inj n _ _ (SSA.Ord.Var.appR_inj _ e)
    exact hx

end Prog

end SSA.Ord
