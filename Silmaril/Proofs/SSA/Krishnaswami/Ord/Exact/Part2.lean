module

public import Silmaril.SSA.Krishnaswami.Ord.Exact.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Exact.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {jmp' : P.Node → Ctx S} {κ : ∀ n, Ren (jmp' n) (P.jmp n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.proof_reg_shrinkJTo (G : Prog P) (G' : Prog (P.shrinkJ jmp' κ))
    (hG : ∀ n, (G'.blk n).ren (κ n) (Ren.id _) = G.blk n)
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A)
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), νΓ' x = νΓ x) : (d.shrinkJTo νΓ' h).reg G' = d.reg G := by
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ₀ hκ₀ sub ih =>
    have hβ : (G'.blk (n.map Subtype.val)).ren ((κ (n.map Subtype.val)).comp κ₀)
          (Ren.appLift (ent (n.map Subtype.val)) ρ) =
        (G.blk (n.map Subtype.val)).ren κ₀ (Ren.appLift _ ρ) := by
      rw [← hG (n.map Subtype.val), Blk.ren_comp]
      rfl
    have hW : (fun (A : S.Ty) (c : Var C A) =>
          ((sub c).shrinkJTo (jmp' := jmp') (κ := κ)
            ((P.shrinkJ jmp' κ).scopeName (n.map Subtype.val) νΓ')
            (scopeName_shrinkJ _ h)).reg G') =
        fun (A : S.Ty) (c : Var C A) => (sub c).reg G := by
      funext A c
      exact ih c _ _
    show ((G'.blk (n.map Subtype.val)).ren ((κ (n.map Subtype.val)).comp κ₀)
          (Ren.appLift _ ρ)).lets.plug
        (.wh C ((G'.blk (n.map Subtype.val)).ren ((κ (n.map Subtype.val)).comp κ₀)
          (Ren.appLift _ ρ)).tmr.rgn
          fun A c => ((sub c).shrinkJTo (jmp' := jmp') (κ := κ)
            ((P.shrinkJ jmp' κ).scopeName (n.map Subtype.val) νΓ')
            (scopeName_shrinkJ _ h)).reg G') =
      ((G.blk (n.map Subtype.val)).ren κ₀ (Ren.appLift _ ρ)).lets.plug
        (.wh C ((G.blk (n.map Subtype.val)).ren κ₀ (Ren.appLift _ ρ)).tmr.rgn
          fun A c => (sub c).reg G)
    rw [hβ, hW]

end Iface

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

theorem proof_exact_exact : G.exact.Exact := by
  intro n B c
  have h : (G.blk n).Occ (G.occRen n c) := (G.occRen_range n _).1 ⟨c, rfl⟩
  rw [← G.exact_blk n] at h
  obtain ⟨y, hy, e⟩ := Blk.Occ_of_ren _ _ _ _ h
  obtain rfl : y = c := G.occRen_inj n _ _ e
  exact hy

end Prog

end SSA.Ord
