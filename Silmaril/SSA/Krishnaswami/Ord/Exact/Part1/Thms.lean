module

public import Silmaril.SSA.Krishnaswami.Ord.Exact.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ord.Exact.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Exact.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## The identity renaming -/

theorem Val.ren_id {Γ : Ctx S} {A : S.Ty} : (v : Val S Γ A) → v.ren (Ren.id Γ) = v :=
  Val.proof_ren_id

theorem Tmr.ren_id {J : Ctx S} : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    τ.ren (Ren.id J) (Ren.id Γ) = τ :=
  @Tmr.proof_ren_id S J

theorem Blk.ren_id {J : Ctx S} : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    β.ren (Ren.id J) (Ren.id Γ) = β :=
  @Blk.proof_ren_id S J

namespace Iface

variable {Γ L : Ctx S}

variable {P : Iface S Γ L} {jmp' : P.Node → Ctx S} {κ : ∀ n, Ren (jmp' n) (P.jmp n)}
  {keep : Lab P.N → Prop} {par : P.KLab keep → Option (P.KLab keep)}

theorem entName_shrinkJ (n : P.Node) ⦃A : S.Ty⦄ (e : Var (ent n) A) :
    (P.shrinkJ jmp' κ).entName n e = P.entName n e :=
  proof_entName_shrinkJ n e

/-- The names of the scope `Γ, x : A, Δ` are the same for the interfaces with fewer labels. -/
theorem scopeName_shrinkJ (n : P.Node) {Γs : Ctx S} {ν ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = ν x) ⦃A : S.Ty⦄
    (x : Var (ext (ent n ++ Γs) (P.bnd n)) A) :
    (P.shrinkJ jmp' κ).scopeName n ν' x = P.scopeName n ν x :=
  proof_scopeName_shrinkJ n h x

/-- (R5) for `J`: a derivation for `Σ` is a derivation for the interfaces with fewer labels, over
the same tree and in the same scope and labels.  In the rule dom only the premise `J ⊆ K'`
mentions `J`, and it is weakened.  (The names `νΓ'` of the scope are those of the derivation, as in
`Der.shrinkTo`.) -/
def Der.shrinkJTo : {Γs : Ctx S} → {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} → {Ks : Ctx S} →
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} → {n : Option (P.KLab keep)} →
    P.Der keep par Γs νΓ Ks νK n → (ν' : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) →
    (∀ ⦃A : S.Ty⦄ (x : Var Γs A), ν' x = νΓ x) → (P.shrinkJ jmp' κ).Der keep par Γs ν' Ks νK n
  | _, _, _, _, _, .dom n C ch hk hpar hinj hsurj ρ hρ κ₀ hκ₀ sub, _, h =>
      Der.dom (P := P.shrinkJ jmp' κ) n C ch hk hpar hinj hsurj ρ
        (fun _ x => (h _).trans (hρ x))
        ((κ (n.map Subtype.val)).comp κ₀) (fun _ x => hκ₀ (κ (n.map Subtype.val) x))
        fun _ c => (sub c).shrinkJTo _ (scopeName_shrinkJ _ h)

/-- (R5) for `J`: a derivation for `Σ` is a derivation for the interfaces with fewer labels. -/
def Der.shrinkJ {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (P.shrinkJ jmp' κ).Der keep par Γs νΓ Ks νK n :=
  d.shrinkJTo νΓ fun _ _ => rfl

/-- (R5) for `J`: the tree is still a dominance tree for the interfaces with fewer labels. -/
theorem Derives.shrinkJ (h : P.Derives keep par) : (P.shrinkJ jmp' κ).Derives keep par :=
  ⟨h.1, h.2.map Der.shrinkJ⟩

end Iface

/-! ## The labels that occur in a block -/

section StrengthenLab

variable {J J' K : Ctx S}

/-- A terminator is the renaming of a terminator typed with any labels that include the ones
that occur in it. -/
theorem Tmr.strengthenLab (κ : Ren J' J) : {Γ : Ctx S} → (τ : Tmr S Γ J) →
    (∀ ⦃B : S.Ty⦄ (ℓ : Var J B), τ.Occ ℓ → ∃ y, κ y = ℓ) →
    ∃ τ' : Tmr S Γ J', τ'.ren κ (Ren.id Γ) = τ :=
  @Tmr.proof_strengthenLab S J J' κ

/-- (R5) for `J`, first half: a block is the renaming of a block typed with any labels that
include the ones that occur in it, with the same scope and the same `Δ`. -/
theorem Blk.strengthenLab (κ : Ren J' J) : {Γ Δ : Ctx S} → (β : Blk S Γ Δ J) →
    (∀ ⦃B : S.Ty⦄ (ℓ : Var J B), β.Occ ℓ → ∃ y, κ y = ℓ) →
    ∃ β' : Blk S Γ Δ J', β'.ren κ (Ren.id Γ) = β :=
  @Blk.proof_strengthenLab S J J' κ

/-- The labels that occur in a renaming are the images of the labels that occur. -/
theorem Tmr.Occ_of_ren (κ : Ren J K) {B : S.Ty} (ℓ : Var K B) : {Γ Γ' : Ctx S} →
    (ρ : Ren Γ Γ') → (τ : Tmr S Γ J) → (τ.ren κ ρ).Occ ℓ → ∃ y, τ.Occ y ∧ κ y = ℓ :=
  @Tmr.proof_Occ_of_ren S J K κ B ℓ

theorem Blk.Occ_of_ren (κ : Ren J K) {B : S.Ty} (ℓ : Var K B) {Γ Γ' Δ : Ctx S} (ρ : Ren Γ Γ')
    (β : Blk S Γ Δ J) (h : (β.ren κ ρ).Occ ℓ) : ∃ y, β.Occ y ∧ κ y = ℓ := by
  have h' : (β.tmr.ren κ (extLift Δ ρ)).Occ ℓ := Blk.tmr_ren κ ρ β ▸ h
  exact Tmr.Occ_of_ren κ ℓ _ _ h'

end StrengthenLab

namespace Prog

variable {Γ L : Ctx S} {P : Iface S Γ L} (G : Prog P)

/-- The restricted label context lists each label once. -/
theorem occRen_inj (n : P.Node) ⦃A : S.Ty⦄ (c c' : Var (G.occCtx n) A)
    (h : G.occRen n c = G.occRen n c') : c = c' :=
  (G.exists_occ n).choose_spec.choose_spec.1 c c' h

/-- The restricted label context lists exactly the labels of `J` that occur in the block. -/
theorem occRen_range (n : P.Node) ⦃A : S.Ty⦄ (x : Var (P.jmp n) A) :
    (∃ c, G.occRen n c = x) ↔ (G.blk n).Occ x :=
  ⟨fun ⟨c, hc⟩ => hc ▸ (G.exists_occ n).choose_spec.choose_spec.2.1 c,
    (G.exists_occ n).choose_spec.choose_spec.2.2 x⟩

theorem exists_exact_blk (n : P.Node) :
    ∃ β' : Blk S (ent n ++ P.use n) (P.bnd n) (G.occCtx n),
      β'.ren (G.occRen n) (Ren.id _) = G.blk n :=
  Blk.strengthenLab _ (G.blk n) fun _ x hx => (G.occRen_range n x).2 hx

/-- The program `G`, each block typed with the labels that occur in it. -/
noncomputable def exact : Prog G.exactIface where
  blk n := (G.exists_exact_blk n).choose

/-- The blocks of `G` are those of `G.exact`, read with the larger label contexts. -/
theorem exact_blk (n : P.Node) : (G.exact.blk n).ren (G.occRen n) (Ren.id _) = G.blk n :=
  (G.exists_exact_blk n).choose_spec

end Prog

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

/-- (R5) for `J`: if `Σ | Γ; L ⊢ D` then the same holds for `Σ` with each `J` restricted to the
labels that occur in its block. -/
theorem Derives.exact (G : Prog P) (h : P.Derives keep par) : G.exactIface.Derives keep par :=
  h.shrinkJ

end Iface

end SSA.Ord
