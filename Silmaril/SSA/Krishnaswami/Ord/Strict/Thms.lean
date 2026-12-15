module

public import Silmaril.SSA.Krishnaswami.Ord.Strict.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Strict

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Strict.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

/-! ## Renaming lemmas for regions -/

namespace Rgn

variable {Γ Δ : Ctx S} {L : Ctx S}

-- Krishnaswami also proves `Rgn.ren_id` in `Ord.RegRen`. Both headers share that theorem.

/-- `let x' = x; r ≈ r`, for `r` weakened under `x`. -/
theorem let_var_wk {A : S.Ty} (q : Rgn S (A :: Γ) L) :
    Eqv (let_ (.var (ε := .pure) .z) (q.ren Ren.wk.lift)) q :=
  proof_let_var_wk q

end Rgn

/-- A map applied to a case distinction on a label of `N ++ L`. -/
theorem Var.appCases_map {L : Ctx S} {A : S.Ty} {α β : Type} (f : α → β) : (N : Ctx S) →
    (l : Var N A → α) → (r : Var L A → α) → (x : Var (N ++ L) A) →
    f (Var.appCases N (motive := fun _ => α) l r x)
      = Var.appCases N (motive := fun _ => β) (fun y => f (l y)) (fun z => f (r z)) x :=
  Var.proof_appCases_map f

namespace Ord

/-! ## Terminators -/

/-- The region of a renamed terminator. -/
theorem Tmr.rgn_ren {J K : Ctx S} (κ : Ren J K) : {Γ Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (τ : Tmr S Γ J) → (τ.ren κ ρ).rgn = (τ.rgn.lren κ).ren ρ :=
  @Tmr.proof_rgn_ren S J K κ

namespace ARgn

variable {Γ Δ : Ctx S} {K L : Ctx S}

theorem rgn_ren (r : ARgn S Γ L) (ρ : Ren Γ Δ) : (r.ren ρ).rgn = r.rgn.ren ρ :=
  proof_rgn_ren r ρ

theorem rgn_lren {K' : Ctx S} (r : ARgn S Γ K) (κ : Ren K K') :
    (r.lren κ).rgn = r.rgn.lren κ :=
  proof_rgn_lren r κ

end ARgn

namespace SRgn

variable {Γ Δ : Ctx S} {K L N N₁ N₂ : Ctx S}

theorem rgn_ren (β : SRgn S Γ L) (ρ : Ren Γ Δ) : (β.ren ρ).rgn = β.rgn.ren ρ :=
  proof_rgn_ren β ρ

theorem rgn_lren {K' : Ctx S} (β : SRgn S Γ K) (κ : Ren K K') :
    (β.lren κ).rgn = β.rgn.lren κ :=
  proof_rgn_lren β κ

theorem rgn_catBlocks (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) {A : S.Ty}
    (z : Var (N₂ ++ N₁) A) :
    (catBlocks W₁ W₂ z).rgn
      = Rgn.catBlocks (fun _ x => (W₁ x).rgn) (fun _ y => (W₂ y).rgn) z :=
  proof_rgn_catBlocks W₁ W₂ z

/-- (c) of the proof of (R2), ssa.md §4.2, where-block: `SSAa(β, W) ≈ β where W`, by (Dist) and
(Fuse)(a). -/
theorem whS_eqv : {Γ L : Ctx S} → (N : Ctx S) → (β : SRgn S Γ (N ++ L)) →
    (W : ∀ ⦃A : S.Ty⦄, Var N A → SRgn S (A :: Γ) (N ++ L)) →
    Rgn.Eqv (β.whS N W).rgn (.wh N β.rgn fun _ x => (W x).rgn) :=
  @proof_whS_eqv S

end SRgn

/-- The clauses of `ANFren` commute with renaming of the expression, so `ANFren a ρ r` is
`ANFlet(x, a[ρ], r)`. -/
theorem ANFren_ren : {ε : Eff} → {Γ Γ' Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} →
    (a : Tm S ε Γ A) → (ρ' : Ren Γ Γ') → (ρ : Ren Γ' Δ) → (r : ARgn S (A :: Δ) L) →
    ANFren (a.ren ρ') ρ r = ANFren a (ρ'.comp ρ) r :=
  @proof_ANFren_ren S

theorem ANFren_eq_ANFlet {ε : Eff} {Γ Δ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) L) : ANFren a ρ r = ANFlet (a.ren ρ) r :=
  (ANFren_ren a ρ (Ren.id Δ) r).symm

/-- The loop of `iter` as a where-block: if the block `ℓ(x)` is
`let w = b; case w {ιl y : q, ιr x' : br ℓ x'}`, then `⟦br ℓ v where ℓ(x) : {…}⟧ = Loop(b; y. q)(v)`.
By fix-nat, to move the continuation `q` into the body, and uniformity, to make the body a
record. -/
theorem wh_loop {Γ Δ : Ctx S} {L : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (ρ : Ren Γ Δ) (q : Reg S (B :: Δ) (lty L)) (v : Tm S .pure Δ A) (W : Blocks S Δ L [A])
    (hW : LEqv (W .z).tr (b.Cren ρ.lift (.case (.var .z)
      ((q.ren (Ren.wk.comp Ren.wk).lift).ssubst (rstr (Ren.appR [A]) .stoup))
      (.app (proj .z .stoup) (.var .z))))) :
    LEqv (Rgn.wh [A] (.br .z v) W).tr (.app (Loop b ρ q) v) :=
  proof_wh_loop b ρ q v W hW

/-- (a) of the proof of (R2), ssa.md §4.2: `⟦ANFlet(x, a[ρ], r)⟧ = C⟦a[ρ]⟧(x. ⟦r⟧)`. -/
theorem tr_ANFren : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    (ρ : Ren Γ Δ) → (r : ARgn S (A :: Δ) L) → LEqv (ANFren a ρ r).rgn.tr (a.Cren ρ r.rgn.tr) :=
  @proof_tr_ANFren S

/-- (a) of the proof of (R2), ssa.md §4.2: `ANFlet(x, a, r) ≈ let x = a; r`. -/
theorem ANFlet_eqv {ε : Eff} {Γ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (r : ARgn S (A :: Γ) L) : Rgn.Eqv (ANFlet a r).rgn (.let_ a r.rgn) :=
  proof_ANFlet_eqv a r

/-- (b) of the proof of (R2), ssa.md §4.2: `ANF(r) ≈ r`. -/
theorem _root_.SSA.Rgn.ANF_eqv : {Γ L : Ctx S} → (r : Rgn S Γ L) → Rgn.Eqv r.ANF.rgn r :=
  @_root_.SSA.Rgn.proof_ANF_eqv S

namespace ARgn

variable {Γ : Ctx S} {L : Ctx S}

/-- (c) of the proof of (R2), ssa.md §4.2: `SSA(r) ≈ r` for an ANF region `r`. -/
theorem ssa_eqv : {Γ L : Ctx S} → (r : ARgn S Γ L) → Rgn.Eqv r.ssa.rgn r.rgn :=
  proof_ssa_eqv

end ARgn

/-- (R2), ssa.md §4.2: `strict(r) ≈ r`. -/
theorem _root_.SSA.Rgn.strict_eqv {Γ L : Ctx S} (r : Rgn S Γ L) : Rgn.Eqv r.strict.rgn r :=
  (ARgn.ssa_eqv r.ANF).trans (Rgn.ANF_eqv r)

/-- (R2), ssa.md §4.2, as a statement about regions: every region is `≈` to a strict region with
the same typing. -/
theorem _root_.SSA.Rgn.exists_strict {Γ L : Ctx S} (r : Rgn S Γ L) :
    ∃ r' : Rgn S Γ L, r'.IsStrict ∧ Rgn.Eqv r' r :=
  ⟨r.strict.rgn, ⟨r.strict, rfl⟩, r.strict_eqv⟩

theorem Blk.rgn_splug {L : Ctx S} : {Γ Δ J : Ctx S} → (β : Blk S Γ Δ J) →
    (q : SRgn S (ext Γ Δ) L) → (β.splug q).rgn = β.lets.plug q.rgn :=
  @Blk.proof_rgn_splug S L

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- (R1), ssa.md §4.1, second half: `reg(D)` is the region of a strict region. -/
theorem Der.rgn_sreg (G : Prog P) {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (d.sreg G).rgn = d.reg G :=
  Der.proof_rgn_sreg G d

/-- (R1), ssa.md §4.1: `reg(D)` is a strict region. -/
theorem Der.reg_isStrict (G : Prog P) {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (d.reg G).IsStrict :=
  ⟨d.sreg G, d.rgn_sreg G⟩

end Iface

end Ord

end SSA
