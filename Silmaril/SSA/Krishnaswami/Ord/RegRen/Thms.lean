module

public import Silmaril.SSA.Krishnaswami.Ord.RegRen.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.RegRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRen.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

theorem Ren.appLift_comp {K K' K'' : Ctx S} (ρ : Ren K K') (ρ' : Ren K' K'') : (N : Ctx S) →
    Ren.appLift N (ρ.comp ρ') = (Ren.appLift N ρ).comp (Ren.appLift N ρ') :=
  Ren.proof_appLift_comp ρ ρ'

theorem Ren.assocInv_appL {K N₁ : Ctx S} {A : S.Ty} : {N₂ : Ctx S} → (y : Var N₂ A) →
    Ren.assocInv (K := K) (N₁ := N₁) N₂ y.appL = (y.appL : Var (N₂ ++ N₁) A).appL
  | _ :: _, .z => rfl
  | _ :: _, .s y => congrArg Var.s (Ren.assocInv_appL y)

theorem Ren.assocInv_appR_appL {K N₁ : Ctx S} {A : S.Ty} : (N₂ : Ctx S) → (x : Var N₁ A) →
    Ren.assocInv (K := K) N₂ (Var.appR N₂ x.appL) = (Var.appR N₂ x : Var (N₂ ++ N₁) A).appL
  | [], _ => rfl
  | _ :: N₂, x => congrArg Var.s (Ren.assocInv_appR_appL N₂ x)

theorem Ren.assocInv_appR_appR {K N₁ : Ctx S} {A : S.Ty} : (N₂ : Ctx S) → (k : Var K A) →
    Ren.assocInv N₂ (Var.appR N₂ (Var.appR N₁ k)) = Var.appR (N₂ ++ N₁) k
  | [], _ => rfl
  | _ :: N₂, k => congrArg Var.s (Ren.assocInv_appR_appR N₂ k)

theorem Ren.assoc_appL_appL {K N₁ N₂ : Ctx S} {A : S.Ty} (y : Var N₂ A) :
    Ren.assoc (K := K) (N₁ := N₁) N₂ (y.appL : Var (N₂ ++ N₁) A).appL = y.appL :=
  (Var.appCases_appL _ _ _).trans (Var.appCases_appL _ _ _)

theorem Ren.assoc_appL_appR {K N₁ N₂ : Ctx S} {A : S.Ty} (x : Var N₁ A) :
    Ren.assoc (K := K) N₂ (Var.appR N₂ x : Var (N₂ ++ N₁) A).appL = Var.appR N₂ x.appL :=
  (Var.appCases_appL _ _ _).trans (Var.appCases_appR N₂ _ _ _)

theorem Ren.assoc_appR {K N₁ N₂ : Ctx S} {A : S.Ty} (k : Var K A) :
    Ren.assoc N₂ (Var.appR (N₂ ++ N₁) k) = Var.appR N₂ (Var.appR N₁ k) :=
  Var.appCases_appR (N₂ ++ N₁) _ _ _

namespace Rgn

variable {Γ Δ Θ : Ctx S} {K K' K'' L : Ctx S}

@[simp]
theorem ren_id (r : Rgn S Γ L) : r.ren (Ren.id Γ) = r :=
  proof_ren_id r

theorem ren_ren (r : Rgn S Γ L) (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (r.ren ρ).ren ρ' = r.ren (ρ.comp ρ') :=
  proof_ren_ren r ρ ρ'

theorem lren_lren (r : Rgn S Γ K) (κ : Ren K K') (κ' : Ren K' K'') :
    (r.lren κ).lren κ' = r.lren (κ.comp κ') :=
  proof_lren_lren r κ κ'

theorem ren_lren (r : Rgn S Γ K) (κ : Ren K K') (ρ : Ren Γ Δ) :
    (r.lren κ).ren ρ = (r.ren ρ).lren κ :=
  proof_ren_lren r κ ρ

theorem abort_ren (a : Tm S .pure Γ .zero) (ρ : Ren Γ Δ) :
    (abort (L := L) a).ren ρ = abort (a.ren ρ) :=
  proof_abort_ren a ρ

theorem abort_lren (a : Tm S .pure Γ .zero) (κ : Ren K K') :
    (abort a).lren κ = abort a :=
  proof_abort_lren a κ

theorem catBlocks_appL {N₁ N₂ : Ctx S}
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) {A : S.Ty} (y : Var N₂ A) :
    catBlocks W₁ W₂ y.appL = (W₂ y).lren (Ren.assocInv N₂) :=
  Var.appCases_appL _ _ y

theorem catBlocks_appR {N₁ N₂ : Ctx S}
    (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → Rgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) {A : S.Ty} (x : Var N₁ A) :
    catBlocks W₁ W₂ (Var.appR N₂ x) = (W₁ x).lren (Ren.assocInv N₂) :=
  Var.appCases_appR N₂ _ _ x

end Rgn

namespace Lets

variable {L K : Ctx S}

theorem plug_lren : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → (q : Rgn S Δ L) → (κ : Ren L K) →
    (e.plug q).lren κ = e.plug (q.lren κ)
  | _, _, .nil, _, _ => rfl
  | _, _, .let_ a e, q, κ => by simp only [plug, Rgn.lren, plug_lren e]
  | _, _, .letpair a e, q, κ => by simp only [plug, Rgn.lren, plug_lren e]

theorem wkBlocks_apply {N : Ctx S} : {Γ Δ : Ctx S} → (e : Lets S Γ Δ) → (W : Blocks S Γ L N) →
    {A : S.Ty} → (x : Var N A) → e.wkBlocks W x = (W x).ren e.wkRen.lift :=
  @proof_wkBlocks_apply S L N

end Lets

namespace Ord

theorem extLift_id : (Δ : Ctx S) → {Γ : Ctx S} → extLift Δ (Ren.id Γ) = Ren.id (ext Γ Δ) :=
  proof_extLift_id

theorem extLift_comp : (Δ : Ctx S) → {Γ Γ' Γ'' : Ctx S} → (ρ : Ren Γ Γ') → (ρ' : Ren Γ' Γ'') →
    extLift Δ (ρ.comp ρ') = (extLift Δ ρ).comp (extLift Δ ρ') :=
  proof_extLift_comp

theorem extLift_extL {A : S.Ty} : (Δ : Ctx S) → {Γ Γ' : Ctx S} → (ρ : Ren Γ Γ') → (x : Var Γ A) →
    extLift Δ ρ (Var.extL x) = Var.extL (ρ x)
  | [], _, _, _, _ => rfl
  | _ :: Δ, _, _, ρ, x => extLift_extL Δ ρ.lift (.s x)

theorem extLift_extR {A : S.Ty} : (Δ : Ctx S) → {Γ Γ' : Ctx S} → (ρ : Ren Γ Γ') → (y : Var Δ A) →
    extLift Δ ρ (Var.extR y) = Var.extR y
  | _ :: Δ, _, _, ρ, .z => extLift_extL Δ ρ.lift .z
  | _ :: Δ, _, _, ρ, .s y => extLift_extR Δ ρ.lift y

/-! ## Values, terminators and blocks -/

theorem Val.ren_ren {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) :
    (v : Val S Γ A) → (v.ren ρ).ren ρ' = v.ren (ρ.comp ρ') :=
  Val.proof_ren_ren ρ ρ'

theorem Val.tm_ren_ren {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (v : Val S Γ A) :
    (v.ren ρ).tm.ren ρ' = (v.ren (ρ.comp ρ')).tm :=
  Val.proof_tm_ren_ren ρ ρ' v

theorem Tmr.rgn_ren_ren {J K : Ctx S} (κ : Ren J K) : {Γ Δ Θ : Ctx S} → (τ : Tmr S Γ J) →
    (ρ : Ren Γ Δ) → (θ : Ren Δ Θ) → (τ.ren κ ρ).rgn.ren θ = (τ.ren κ (ρ.comp θ)).rgn :=
  @Tmr.proof_rgn_ren_ren S J K κ

theorem Tmr.rgn_ren_lren {J K K' : Ctx S} (κ : Ren J K) (μ : Ren K K') : {Γ Δ : Ctx S} →
    (τ : Tmr S Γ J) → (ρ : Ren Γ Δ) → (τ.ren κ ρ).rgn.lren μ = (τ.ren (κ.comp μ) ρ).rgn :=
  @Tmr.proof_rgn_ren_lren S J K K' κ μ

theorem Blk.tmr_ren {J K : Ctx S} (κ : Ren J K) : {Γ Γ' Δ : Ctx S} → (ρ : Ren Γ Γ') →
    (β : Blk S Γ Δ J) → (β.ren κ ρ).tmr = β.tmr.ren κ (extLift Δ ρ) :=
  @Blk.proof_tmr_ren S J K κ

/-- The bindings of a block do not mention its labels. -/
theorem Blk.lets_ren_lab {J K K' : Ctx S} (κ : Ren J K) (κ' : Ren J K') : {Γ Γ' Δ : Ctx S} →
    (ρ : Ren Γ Γ') → (β : Blk S Γ Δ J) → (β.ren κ ρ).lets = (β.ren κ' ρ).lets :=
  @Blk.proof_lets_ren_lab S J K K' κ κ'

theorem Blk.plug_ren {J K L : Ctx S} (κ : Ren J K) : {Γ Γ' Γ'' Δ : Ctx S} → (ρ : Ren Γ Γ') →
    (θ : Ren Γ' Γ'') → (β : Blk S Γ Δ J) → (q : Rgn S (ext Γ' Δ) L) →
    ((β.ren κ ρ).lets.plug q).ren θ = (β.ren κ (ρ.comp θ)).lets.plug (q.ren (extLift Δ θ)) :=
  @Blk.proof_plug_ren S J K L κ

theorem Blk.wkRen_lets {J : Ctx S} {A : S.Ty} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    (x : Var Γ A) → β.lets.wkRen x = Var.extL x :=
  @Blk.proof_wkRen_lets S J A

theorem Blk.tmr_rgn_lren {J K K' Γ Γ' Δ : Ctx S} (κ : Ren J K) (μ : Ren K K') (ρ : Ren Γ Γ')
    (β : Blk S Γ Δ J) : (β.ren κ ρ).tmr.rgn.lren μ = (β.ren (κ.comp μ) ρ).tmr.rgn :=
  Blk.proof_tmr_rgn_lren κ μ ρ β

variable {Γ' Γ Δ J K : Ctx S}

theorem lvl_ren {Θ : Ctx S} (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) (C : Ctx S) (κ : Ren J (C ++ K))
    (W : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K)) (θ : Ren Γ Θ) :
    (lvl B ρ C κ W).ren θ = lvl B (ρ.comp θ) C κ fun _ c => (W c).ren (extLift Δ θ).lift := by
  simp only [lvl, Blk.plug_ren, Rgn.ren, Blk.tmr_ren, Tmr.rgn_ren_ren, extLift_comp]

theorem lvl_lren {K' : Ctx S} (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) (C : Ctx S)
    (κ : Ren J (C ++ K)) (W : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K))
    (μ : Ren K K') :
    (lvl B ρ C κ W).lren μ =
      lvl B ρ C (κ.comp (Ren.appLift C μ)) fun _ c => (W c).lren (Ren.appLift C μ) := by
  simp only [lvl, Lets.plug_lren, Rgn.lren, Blk.tmr_rgn_lren]
  rw [Blk.lets_ren_lab κ (κ.comp (Ren.appLift C μ))]

theorem lvl_congr (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) (C : Ctx S) (κ : Ren J (C ++ K))
    {W W' : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K)}
    (h : ∀ ⦃A : S.Ty⦄ (c : Var C A), Rgn.Eqv (W c) (W' c)) :
    Rgn.Eqv (lvl B ρ C κ W) (lvl B ρ C κ W') :=
  Lets.plug_congr _ (Rgn.Eqv.wh_congr (Rgn.Eqv.refl _) h)

/-- (Perm) for a level: the children may be listed in another order. -/
theorem lvl_perm (B : Blk S Γ' Δ J) (ρ : Ren Γ' Γ) {C C' : Ctx S} (π : Ren C C') (π' : Ren C' C)
    (hπ : ∀ ⦃A : S.Ty⦄ (x : Var C' A), π (π' x) = x) (κ : Ren J (C ++ K)) (κ' : Ren J (C' ++ K))
    (hκ : κ = κ'.comp (Ren.appMap K π'))
    (W : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δ) (C ++ K))
    (W' : ∀ ⦃A : S.Ty⦄, Var C' A → Rgn S (A :: ext Γ Δ) (C' ++ K))
    (hW : ∀ ⦃A : S.Ty⦄ (x : Var C A), Rgn.Eqv (W x) ((W' (π x)).lren (Ren.appMap K π'))) :
    Rgn.Eqv (lvl B ρ C κ W) (lvl B ρ C' κ' W') :=
  proof_lvl_perm B ρ π π' hπ κ κ' hκ W W' hW

/-- (H2), ssa.md §4.3, for levels.  On the left the blocks `W_C` are declared inside the child
`b`, with the children `W_M` of `b`; on the right they are siblings of `b`. -/
theorem lvl_hoist {Γa' Δa J_a Γb' Δb J_b M C R : Ctx S} {B : S.Ty}
    (B_a : Blk S Γa' Δa J_a) (ρ_a : Ren Γa' Γ) (κ_a : Ren J_a ((B :: R) ++ K))
    (B_b : Blk S Γb' Δb J_b) (ρ_b : Ren Γb' (B :: ext Γ Δa))
    (κ_b : Ren J_b (M ++ (C ++ ((B :: R) ++ K))))
    (W_R : ∀ ⦃A : S.Ty⦄, Var R A → Rgn S (A :: ext Γ Δa) ((B :: R) ++ K))
    (W_C : ∀ ⦃A : S.Ty⦄, Var C A → Rgn S (A :: ext Γ Δa) (C ++ ((B :: R) ++ K)))
    (W_M : ∀ ⦃A : S.Ty⦄, Var M A →
      Rgn S (A :: ext (B :: ext Γ Δa) Δb) (M ++ (C ++ ((B :: R) ++ K)))) :
    Rgn.Eqv
      (lvl B_a ρ_a (B :: R) κ_a (Rgn.consBlocks
        (lvl B_b ρ_b (M ++ C) (κ_b.comp (Ren.assocInv M))
          (Rgn.catBlocks (fun _ c => ((W_C c).ren (wkExt B Δb).lift).lren (Ren.appR M)) W_M))
        W_R))
      (lvl B_a ρ_a (C ++ (B :: R)) ((κ_a.comp (Ren.appR C)).comp (Ren.assocInv C))
        (Rgn.catBlocks
          (Rgn.consBlocks (lvl B_b ρ_b M κ_b W_M) fun _ r => (W_R r).lren (Ren.appR C))
          W_C)) :=
  proof_lvl_hoist B_a ρ_a κ_a B_b ρ_b κ_b W_R W_C W_M

end Ord

end SSA
