module

public import Silmaril.SSA.Krishnaswami.Ord.DC3.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.DC3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DC3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## Renaming by the identity -/

theorem Val.ren_id_eq {Γ : Ctx S} {A : S.Ty} : (v : Val S Γ A) → v.ren (Ren.id Γ) = v :=
  Val.proof_ren_id_eq

theorem Tmr.ren_id_eq {J : Ctx S} : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    τ.ren (Ren.id J) (Ren.id Γ) = τ :=
  @Tmr.proof_ren_id_eq S J

theorem Blk.ren_id_eq {J : Ctx S} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    β.ren (Ren.id J) (Ren.id Γ) = β :=
  @Blk.proof_ren_id_eq S J

/-- A terminator renamed, as a region. -/
theorem Tmr.rgn_ren_id {J Γ Δ : Ctx S} (τ : Tmr S Γ J) (ρ : Ren Γ Δ) :
    (τ.ren (Ren.id J) ρ).rgn = τ.rgn.ren ρ :=
  Tmr.proof_rgn_ren_id τ ρ

section ExtThin

variable {Γ Γ' Δ Δ' : Ctx S}

theorem extThin_extL (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) {A : S.Ty} (x : Var Γ' A) :
    extThin θ σ (Var.extL (Δ := Δ') x) = Var.extL (σ x) :=
  proof_extThin_extL θ σ x

theorem extThin_extR (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) {A : S.Ty} (y : Var Δ' A) :
    extThin θ σ (Var.extR (Γ := Γ') y) = Var.extR (θ y) :=
  proof_extThin_extR θ σ y

/-- A binding that both blocks make. -/
theorem extThin_lift {A : S.Ty} (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) :
    extThin (Δ' := A :: Δ') (Δ := A :: Δ) θ.lift σ = extThin θ (σ.lift (A := A)) :=
  proof_extThin_lift θ σ

/-- A binding that only the larger block makes. -/
theorem extThin_wk {A : S.Ty} (θ : Ren Δ' Δ) (σ : Ren Γ' Γ) :
    extThin (Δ := A :: Δ) (θ.comp Ren.wk) σ = extThin θ (σ.comp (Ren.wk (A := A))) :=
  proof_extThin_wk θ σ

end ExtThin

namespace Blk.Dead

variable {J : Ctx S}

/-- Nothing need be removed. -/
theorem refl : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) → Blk.Dead (Ren.id Γ) (Ren.id Δ) β β :=
  @proof_refl S J

variable {Γ Γ' Δ Δ' : Ctx S} {σ : Ren Γ' Γ} {θ : Ren Δ' Δ} {β : Blk S Γ Δ J} {β' : Blk S Γ' Δ' J}

/-- The variables that the smaller block binds are distinct variables of the larger. -/
theorem inj (h : Blk.Dead σ θ β β') : ∀ ⦃A : S.Ty⦄ (y y' : Var Δ' A), θ y = θ y' → y = y' :=
  @proof_inj S J Γ Γ' Δ Δ' σ θ β β' h

/-- The terminator of the larger block is that of the smaller, in the larger scope. -/
theorem tmr (h : Blk.Dead σ θ β β') : β.tmr = β'.tmr.ren (Ren.id J) (extThin θ σ) :=
  proof_tmr h

/-- The relation is kept by renaming both blocks. -/
theorem ren {K : Ctx S} (κ : Ren J K) (h : Blk.Dead σ θ β β') :
    ∀ {Γ₁ Γ₁' : Ctx S} (ρ : Ren Γ Γ₁) (ρ' : Ren Γ' Γ₁') (ρs : Ren Γ₁' Γ₁),
      σ.comp ρ = ρ'.comp ρs → Blk.Dead ρs θ (β.ren κ ρ) (β'.ren κ ρ') :=
  @proof_ren S J Γ Γ' Δ Δ' σ θ β β' K κ h

/-- (DC3), ssa.md §4.4, for the bindings of a block: `e; q ≈ e'; q'`, where `e'` is `e` without its dead
instructions, when `q ≈ q'`.  The right side is read in the scope of the left. -/
theorem plug_eqv {K : Ctx S} (h : Blk.Dead σ θ β β') :
    ∀ {q : Rgn S (ext Γ Δ) K} {q' : Rgn S (ext Γ' Δ') K}, Rgn.Eqv q (q'.ren (extThin θ σ)) →
      Rgn.Eqv (β.lets.plug q) ((β'.lets.plug q').ren σ) :=
  @proof_plug_eqv S J Γ Γ' Δ Δ' σ θ β β' K h

/-! The three instructions of (DC3), at the head of a block: the rest of the block, `β'`, does not
use the variables they bind. -/

/-- `let x = v; β'` without `let x = v`. -/
theorem head_let {Γ Δ : Ctx S} {A : S.Ty} (v : Val S Γ A) (β' : Blk S Γ Δ J) :
    Blk.Dead (Ren.id Γ) ((Ren.id Δ).comp Ren.wk) (.let_ v (β'.ren (Ren.id J) Ren.wk)) β' := by
  have h := (refl β').ren (Ren.id J) (Ren.wk (A := A)) (Ren.id Γ) Ren.wk rfl
  rw [Blk.ren_id_eq] at h
  exact .drop_let v h

/-- `let x = p(v); β'` without `let x = p(v)`, for a pure instruction `p`. -/
theorem head_pop {Γ Δ : Ctx S} (p : S.POp) (v : Val S Γ (S.psrc p)) (β' : Blk S Γ Δ J) :
    Blk.Dead (Ren.id Γ) ((Ren.id Δ).comp Ren.wk) (.pop p v (β'.ren (Ren.id J) Ren.wk)) β' := by
  have h := (refl β').ren (Ren.id J) (Ren.wk (A := S.ptrg p)) (Ren.id Γ) Ren.wk rfl
  rw [Blk.ren_id_eq] at h
  exact .drop_pop p v h

/-- `let (x, y) = v; β'` without `let (x, y) = v`. -/
theorem head_letpair {Γ Δ : Ctx S} {A B : S.Ty} (v : Val S Γ (.prod A B)) (β' : Blk S Γ Δ J) :
    Blk.Dead (Ren.id Γ) ((Ren.id Δ).comp (Ren.wk.comp Ren.wk))
      (.letpair v (β'.ren (Ren.id J) (Ren.wk.comp Ren.wk))) β' :=
  proof_head_letpair v β'

end Blk.Dead

section Names

variable {Γ N : Ctx S} {bnd bnd' : Option (Lab N) → Ctx S}

theorem GVar.map_inj {θ : ∀ n, Ren (bnd' n) (bnd n)}
    (hθ : ∀ n ⦃A : S.Ty⦄ (y y' : Var (bnd' n) A), θ n y = θ n y' → y = y') {A : S.Ty}
    {g g' : GVar Γ N bnd' A} (h : g.map θ = g'.map θ) : g = g' :=
  GVar.proof_map_inj hθ h

end Names

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {bnd' : P.Node → Ctx S}
  {useName' : ∀ (n : P.Node) ⦃A : S.Ty⦄, Var (P.use n) A → GVar Γ P.N bnd' A}
  {θ : ∀ n, Ren (bnd' n) (P.bnd n)}

theorem entName_thin (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    P.entName n e = GVar.map θ ((P.thin bnd' useName').entName n e) :=
  proof_entName_thin n e

variable {Γs Γs' : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
  {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → GVar Γ P.N bnd' A} {ρs : Ren Γs' Γs}

/-- The embedding of the scope of the children in the new program preserves names. -/
theorem scopeName_thin (n : P.Node)
    (ha : ∀ ⦃A : S.Ty⦄ (y : Var Γs' A), νΓ (ρs y) = (νΓ' y).map θ) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs') (bnd' n)) A) :
    P.scopeName n νΓ (extThin (θ n) (Ren.appLift (ent n) ρs) x) =
      GVar.map θ ((P.thin bnd' useName').scopeName n νΓ' x) :=
  proof_scopeName_thin n ha x

/-- The scope of the children in the new program has every variable of the old one whose name is
a name of the new program. -/
theorem scopeName_thin_surj (n : P.Node)
    (hb : ∀ ⦃A : S.Ty⦄ (y : Var Γs A) (g : GVar Γ P.N bnd' A), νΓ y = g.map θ → ∃ y', ρs y' = y)
    ⦃A : S.Ty⦄ (y : Var (ext (ent n ++ Γs) (P.bnd n)) A) (g : GVar Γ P.N bnd' A)
    (h : P.scopeName n νΓ y = g.map θ) :
    ∃ y' : Var (ext (ent n ++ Γs') (bnd' n)) A,
      extThin (θ n) (Ren.appLift (ent n) ρs) y' = y :=
  proof_scopeName_thin_surj n hb y g h

variable {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}
  {G : Prog P} {G' : Prog (P.thin bnd' useName')}

/-- (DC3), ssa.md §4.4, at a node of the tree.  `G'` is `G` with dead instructions removed
(`hG`), and no block assumes a variable that was removed (`hname`).

A derivation for `G` at `n`, in the scope `Γs`, gives a derivation for `G'` at `n`, over the same
tree and with the same labels, in any scope `Γs'` of the new program that embeds in `Γs` (`ρs`, `ha`)
and has the variables of `Γs` that were not removed (`hb`).  The two regions are `≈`, the second read
in the scope `Γs`. -/
theorem Der.exists_thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n))
    {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) :
    ∀ {Γs' : Ctx S} (νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → GVar Γ P.N bnd' A) (ρs : Ren Γs' Γs),
      (∀ ⦃A : S.Ty⦄ (y : Var Γs' A), νΓ (ρs y) = (νΓ' y).map θ) →
      (∀ ⦃A : S.Ty⦄ (y : Var Γs A) (g : GVar Γ P.N bnd' A), νΓ y = g.map θ → ∃ y', ρs y' = y) →
      ∃ d' : (P.thin bnd' useName').Der keep par Γs' νΓ' Ks νK n,
        Rgn.Eqv (d.reg G) ((d'.reg G').ren (Ren.appLift _ ρs)) :=
  @Der.proof_exists_thin S Γ L P bnd' useName' θ keep par G G' hname hG Γs νΓ Ks νK n d

/-- (DC3), ssa.md §4.4: the tree stays a dominance tree, with the variables removed from the `Δ` of
their blocks. -/
theorem Derives.thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n)) (h : P.Derives keep par) :
    (P.thin bnd' useName').Derives keep par :=
  Derives.proof_thin hname hG h

/-- (DC3) Dead instructions, ssa.md §4.4.  Let `G'` be `G` with dead instructions removed: in each
block, some instructions `let x = v`, `let (x, y) = v` and `let x = p(v)` with `p` pure, whose variables
are not used later in the block (`hG`) and are not assumed by any block (`hname`).  Then for
derivations of the two programs over the same tree, `reg(D)` stays the same up to `≈`. -/
theorem Der.reg_thin (hname : ∀ (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.use n) A),
      (useName' n x).map θ = P.useName n x)
    (hG : ∀ n, Blk.Dead (Ren.id _) (θ n) (G.blk n) (G'.blk n)) (hroot : Rooted par)
    (d : P.Der keep par Γ P.inpName L P.exitName none)
    (d' : (P.thin bnd' useName').Der keep par Γ (P.thin bnd' useName').inpName L
      (P.thin bnd' useName').exitName none) :
    Rgn.Eqv (d.reg G) (d'.reg G') :=
  Der.proof_reg_thin hname hG hroot d d'

end Iface

end SSA.Ord
