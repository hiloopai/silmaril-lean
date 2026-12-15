module

public import Silmaril.SSA.Krishnaswami.Ord.RegNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegRel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Comparing the regions of two derivations (for ssa.md §4.3)

Two derivations at the same node, over two trees and in two scopes, are compared in a third scope
`Γ₀` and third labels `K₀` to which both map by name-preserving renamings: `Der.rr` is `reg(D)`
renamed, and `Rel d d'` says that the two renamed regions are `≈`, for every such `Γ₀` and `K₀`
that are `Good`.

* `Der.rr_dom`: a renamed `reg(D)` is a level (`lvl`) whose blocks are the renamed regions of the
  children.
* `Der.rr_eqv_lvl`: it is `≈` to any level for the same block in the same scope, whatever the
  order in which the children are listed.
* `Rel.dom`: two instances of the rule dom with the same children are related when their
  children are.
* `RelAt.of_agree`: (T), two derivations are related on a part of the tree where the two trees
  have the same children, given that they are related where that part ends.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} (G : Prog P)
  {par par' : P.KLab keep → Option (P.KLab keep)}

variable {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
  {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {Γs' : Ctx S}
  {νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A} {Ks' : Ctx S}
  {νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A} {Γ₀ K₀ Γ₁ K₁ : Ctx S}

/-- `reg(D)` in the scope `Γ₀` with the labels `K₀`, along the renamings `σ` and `lam`. -/
def Der.rr {n : Option (P.KLab keep)} (d : P.Der keep par Γs νΓ Ks νK n) (σ : Ren Γs Γ₀)
    (lam : Ren Ks K₀) : Rgn S (ent (n.map Subtype.val) ++ Γ₀) K₀ :=
  ((d.reg G).ren (Ren.appLift _ σ)).lren lam

theorem Der.rr_ren {n : Option (P.KLab keep)} (d : P.Der keep par Γs νΓ Ks νK n) (σ : Ren Γs Γ₀)
    (lam : Ren Ks K₀) (θ : Ren Γ₀ Γ₁) :
    (d.rr G σ lam).ren (Ren.appLift _ θ) = d.rr G (σ.comp θ) lam := by
  simp only [Der.rr, Rgn.ren_lren, Rgn.ren_ren, ← Ren.appLift_comp]

theorem Der.rr_lren {n : Option (P.KLab keep)} (d : P.Der keep par Γs νΓ Ks νK n) (σ : Ren Γs Γ₀)
    (lam : Ren Ks K₀) (μ : Ren K₀ K₁) : (d.rr G σ lam).lren μ = d.rr G σ (lam.comp μ) := by
  simp only [Der.rr, Rgn.lren_lren]

theorem Der.rr_id {n : Option (P.KLab keep)} (d : P.Der keep par Γs νΓ Ks νK n) :
    d.rr G (Ren.id _) (Ren.id _) = d.reg G := by
  simp only [Der.rr, Ren.appLift_id, Rgn.ren_id, Rgn.lren_id]

/-! ## The relation -/

/-- The regions of two derivations at the same node are `≈` in every good scope and labels to
which both derivations map. -/
def Rel {n : Option (P.KLab keep)} (d : P.Der keep par Γs νΓ Ks νK n)
    (d' : P.Der keep par' Γs' νΓ' Ks' νK' n) : Prop :=
  ∀ ⦃Γ₀ K₀ : Ctx S⦄ (ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A)
    (νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A) (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀)
    (lam : Ren Ks K₀) (lam' : Ren Ks' K₀), NP νΓ ν₀ σ → NP νΓ' ν₀ σ' → NP νK νK₀ lam →
    NP νK' νK₀ lam' → Good par' n ν₀ νK₀ → Rgn.Eqv (d.rr G σ lam) (d'.rr G σ' lam')

/-- `Rel` for two derivations at blocks that are equal, but not by definition. -/
def Rel₁ {A : S.Ty} {x x' : Var P.N A} {hx : keep ⟨A, x⟩} {hx' : keep ⟨A, x'⟩}
    (d : P.Der keep par Γs νΓ Ks νK (some ⟨⟨A, x⟩, hx⟩))
    (d' : P.Der keep par' Γs' νΓ' Ks' νK' (some ⟨⟨A, x'⟩, hx'⟩)) : Prop :=
  ∀ ⦃Γ₀ K₀ : Ctx S⦄ (ν₀ : ∀ ⦃A : S.Ty⦄, Var Γ₀ A → P.VarName A)
    (νK₀ : ∀ ⦃A : S.Ty⦄, Var K₀ A → P.LabName A) (σ : Ren Γs Γ₀) (σ' : Ren Γs' Γ₀)
    (lam : Ren Ks K₀) (lam' : Ren Ks' K₀), NP νΓ ν₀ σ → NP νΓ' ν₀ σ' → NP νK νK₀ lam →
    NP νK' νK₀ lam' → Good par' (some ⟨⟨A, x'⟩, hx'⟩) ν₀ νK₀ →
    Rgn.Eqv (d.rr G σ lam) (d'.rr G σ' lam')

/-- Any two derivations at `n`, over `par` and over `par'`, are related. -/
def RelAt (par par' : P.KLab keep → Option (P.KLab keep)) (n : Option (P.KLab keep)) : Prop :=
  ∀ ⦃Γs Ks Γs' Ks' : Ctx S⦄ ⦃νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A⦄
    ⦃νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A⦄ ⦃νΓ' : ∀ ⦃A : S.Ty⦄, Var Γs' A → P.VarName A⦄
    ⦃νK' : ∀ ⦃A : S.Ty⦄, Var Ks' A → P.LabName A⦄ (d : P.Der keep par Γs νΓ Ks νK n)
    (d' : P.Der keep par' Γs' νΓ' Ks' νK' n), Rel G d d'

end Iface

end SSA.Ord
